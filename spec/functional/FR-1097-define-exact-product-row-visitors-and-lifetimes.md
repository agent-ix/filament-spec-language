---
id: FR-1097
org: agent-ix
title: "Define exact product rows and visitor lifetimes"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-101, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-120, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-126, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-127, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-1071, type: depends_on }
---
# FR-1097: Define exact product rows and visitor lifetimes

## Description

This requirement defines shared concrete stepping and borrowed observation
for EN-1 model and product data. One prepared relation lends exact rows and
occurrences to state admission. FR-101 and the consumer's checked semantics
continue to determine ordering, search and settlement. Ordinary breadth-first
consumers share FIFO discovery. Specialist consumers retain their own position
semantics, work selection and result construction.

Migrate public ordinary invariant checking first, then the remaining ordinary
safety requests. Each complete caller cutover SHALL replace its live
execution path and remove the code it displaces in the same change.
Unmoved safety, liveness, refinement, protocol, hyperproperty and other callers
continue on their existing implementations. A migrated caller SHALL cover
its exact semantics within the shared interface, with any unsupported native
site using prepared exact evaluation. The cutover SHALL introduce no
transitional adapter, dual execution or additional search route.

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

## Shared stepping, publication, and ordinary breadth-first search

The shared runtime SHALL provide one checked stepping interface, one exact
state store, and one FIFO driver for ordinary breadth-first search. These are
common plumbing, not a common search algorithm: each consumer retains its
position identity, work selection, semantic limits, enabledness, settlement,
and result interpretation. The common implementation belongs below its
consumers and SHALL accept authenticated operations without depending on an
engine, evaluator, or replay crate.

### C1 and C3 rows and stepping

The row view SHALL represent arbitrary fixed word stride and owner-checked
indirect immutable segments. Equality SHALL compare complete semantic content
across compatible owners and SHALL not use an allocator address or local
segment index as identity. A checked delta, when present, SHALL be issued by
the producer and bind the authenticated parent and post-state views to their
actual dirty header and payload ranges. Applying a delta is an optimization;
it SHALL produce the same complete row identity as the post-state view.

One stepping interface SHALL serve direct, prepared, and interpreted
operations. It SHALL preserve source-occurrence identity and candidate
position independently from output order, including disabled positions,
duplicate occurrences, self-loops, undefined and refused outcomes, and typed
execution failures. Successful outputs SHALL follow FR-101 canonical order:
unsigned JCS transition-identity bytes, then post-state key bytes, then the
original occurrence to break identical transition/post-key ties. Findings
retain their specified finding precedence and source occurrence. A bounded
visit SHALL resume the same producer-owned continuation: completed work and
findings are not repeated, a paused next position remains unexecuted and
uncharged, and borrowed rows, scratch, or mutable evaluation context do not
escape a suspension. All applicable findings for a parent SHALL be resolved
before admitting its children. No caller may perform an unconditional scan
and then replay the same parent to recover ordered results.

A continuation SHALL be bound to its request owner and the same authenticated
parent visit. Its only states are ready, paused, complete, and failed. Ready
may resume; a bounded page may move ready to paused or complete, and a resumed
paused continuation may remain paused or become complete. An execution or
provider error moves ready or paused to failed. Complete and failed
continuations cannot resume. A request, parent, visit, or occurrence mismatch
is a typed stale or foreign-owner refusal and cannot execute work.
Cancellation or dropping a paused continuation makes it nonresumable,
discards its uncommitted page, and releases its candidate, staging, and merge
reservations. Already committed pages remain valid, but cannot make children
eligible until the parent visit completes.

### Checked finite-domain loans

The admitted model SHALL lend its effective fields, potential receivers,
and checked action declarations. The action loan SHALL preserve the argument
and result descriptors and the original effect frame. Its choice domains
SHALL cover every candidate field value permitted by that frame, including
the fields of creatable types and distinct optional field absence. The
concrete cursor decides membership, anchored writes, and accepted choices.

When a value domain can be ranked, the loan SHALL expose the complete
candidate domain in the existing checked ranker's order. The receiver loan
SHALL use the shared population, object key, and effective type order.
The model SHALL distinguish a complete empty domain from an incomplete
domain or a stopped rank preparation. Incomplete reference coverage SHALL
refuse a rank when a missing population can supply a reference conforming
to a target in the checked type, including nested targets. Unrelated domain
gaps SHALL leave complete ranks available. A loan SHALL refuse descriptors
issued by another model owner, including a separately admitted copy of the
same model.

### C2 exact identity and transactional publication

Each search domain SHALL use owner-scoped stable logical IDs that do not
change when an index, row arena, or spill representation grows, compacts, or
evicts physical storage. A model row ID identifies complete C1 row content; a
product position ID identifies the complete ordered model-row tuple and
typed product remainder. Model-only searches MAY elide the product-position
table. Equal model rows with unequal observable product state SHALL remain
distinct positions.

In exact mode, the index MAY use fingerprint buckets to select candidates,
but it SHALL compare complete typed content and prove closure over exact
identity. Typed and byte-key domains SHALL remain distinct. In opt-in
approximate fingerprint-identity mode, the fingerprint itself can merge
distinct contents; a clean completion SHALL settle inconclusive under FR-126
and SHALL NOT claim exact closure. Live row loans SHALL pin the content they
read. Compression and fingerprint projection are optional physical policies
behind the same loan and identity contract. Bit-state membership is not an
exact mode. Spill and resident capacity accounting SHALL include
reservations, pinned loans, retained predecessors and edges, frontier
storage, resize overlap, and required merge workspace.

The neutral shared C2 store, transaction, and ordinary FIFO SHALL live in
`fsl-eval-kernel`. Producer loans and evaluator-specific row construction
remain above it; the shared crate SHALL not depend on an evaluator, engine, or
replay crate. One C2 publication transaction SHALL admit roots, checked
successors, and authenticated synthetic or alias targets. A root is
authorized by its producer-issued root loan and original root ordinal. A
checked successor is authorized by its producer issuer, exact parent visit,
observation context, and checked step occurrence. A synthetic target or
alias is authorized only by its owning product/reduction issuer and the
authenticated source position and context that define its identity and
predecessor. Foreign issuers, parents, visits, contexts, and stale
occurrences SHALL be refused before publication. The target identity SHALL
be derived from that authorization and complete typed product remainder; the
caller SHALL NOT pair an unrelated key with a row.

The transaction first probes borrowed content. A successful hit reuses the
existing logical ID and first predecessor. It appends a required product edge
even when the destination already exists or the state capacity is full. If
the hit-edge reservation or precommit cancellation poll fails, it appends no
new edge and releases the temporary reservation; existing state and
predecessor remain unchanged. On a miss, it checks state capacity before
retaining target storage, reserves row custody, index, product payload, first
predecessor, FIFO eligibility, and required edge capacity, and stages every
fallible write before making any part visible. It polls cancellation before
publication. Commit makes the staged state and predecessor visible together;
dropping an unpublished transaction releases all reservations and leaves no
partial row, ID, predecessor, edge, or FIFO entry. Allocation, storage,
cancellation, and stale-owner failures remain typed.

For concurrent ordered publication, a bounded parent batch commits only its
contiguous ready prefix in parent and page order. Private pages carry their
request, parent ticket, visit identity, and page ordinal, not a cached C2
vacancy or a published ID. The publisher rechecks freshness against current
committed state before publication and discards later speculative work after
a stop. No page may publish before the full parent-finding preflight
completes. Each committed page may publish its ordered state IDs and required
edges without staging the entire parent. Those IDs are not eligible for FIFO
expansion until every page for the parent and all required terminal/stutter
edges have committed and the parent closes. An open edge range remains
unreadable; only the completed close makes the whole range readable. If a
later page fails or is cancelled, the earlier committed prefix remains valid,
the search is incomplete, no children from that parent are released, and the
open range stays unreadable. Serial publication is the inline execution of
the same transaction; it does not require channels or a second insertion
path.

The ordinary FIFO consumes the original root stream in canonical source
order, assigning one root ordinal per source root even when product expansion
produces zero or multiple positions. It preserves first-discovery
predecessors, a monotone head and level boundary, and discovery order across
bounded publication. FR-101 owns ordinary horizon behavior: at the FIFO head,
the coordinator checks empty-frontier and horizon conditions before starting
the parent, and a depth-k state is left unstarted. The shared runtime SHALL
not probe enabledness or execute a finding/step read at a depth boundary. Any
consumer-specific edge-local horizon rule remains with that consumer. A child
that reaches a finding barrier waits at its FIFO position so earlier parent
findings can still win. Product-specific search schedules and charge points
remain owned by their engines and use the same C2 transaction only when that
caller is moved.

### C4 and C5 product observations

C4 reads SHALL be bound to the prepared relation and use the original
evaluation context. Each read returns an owned typed predicate reading before
C5 emits or C2 publishes a target; the reader's mutable evaluation borrow
ends before another target is processed. C5 consumes authenticated model
steps and emits zero or more complete typed product positions and ordered
edge payloads. It establishes raw enabledness before product filtering or
synthetic stutter, including steps that emit no product target. Product
identity includes the full ordered model-row tuple and all observable typed
remainder state.

Product edges are an explicit retention policy. When retained, every ordered
edge occurrence is recorded on both hits and misses. Absent, open, and closed
edge ranges are distinct; consumers of completed graphs read only closed
ranges. A range closes only after the parent's model expansion and all
required terminal or stutter edges complete. Weights, time, inverse
transforms, and reduction data are retained when the owning consumer needs
them. C5 never creates C2 IDs or controls FIFO movement; reduction decisions
that alter admission are settled before C2 publication.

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
| Refinement | Concrete and abstract state references, refinement history, alignment/mapping identity, and the canonically state-key-sorted hidden candidate set. Incoming candidate occurrences remain ordered edge provenance. |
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

### Owner-scoped identity

A compact integer is meaningful only within the owner that issued it. Every
cross-interface handle SHALL therefore be opaque and owner-bound, or be a
borrowed view whose constructor verifies its owner. Constructors for layout,
field, segment, candidate, store, product-machine, graph, and history IDs SHALL
be private to their issuing owner. A consumer SHALL NOT pair independently
constructed handles because their local ordinals happen to match.

The owner token is a process-local guard, not persisted semantic identity.
Persistence and cross-process handoff SHALL use the existing canonical schema,
model, claim, operation, and property identities, then validate and rebind
local handles on import. A type-level lifetime or shared borrow alone does not
prove that rows, references, clocks, history, or products came from the same
owner. Owner checks SHALL occur at each boundary that can exchange such data.

| Contract | Owner-bound data crossing its boundary |
| --- | --- |
| C1 | `RowRef`, field and nested-field handles, variable-value locations, model references, and schema-compatible row comparisons. |
| C2 | Product-state IDs, root ordinals, predecessor parents, candidate occurrences, permutations, retained edges, and store visits. |
| C3 | An admitted root loan with its own anchor and deferred findings, plus a producer-issued step occurrence and all of its post-state, operation, receiver, arguments, choice, result, effects, and origin custody. |
| C4 | Current and pre-state rows, operation bindings, receiver instances, related rows, history, clocks, and predicate occurrences. |
| C5 | Ordered model-row tuples, property-machine state, edge labels, and product-owned witness or acceptance data. |
| C6 | A concrete witness endpoint, its discovery history, originating subject and claim, and the paired evidence mode. |

### C1. Rows and values

The evaluator owns the semantic layout. Its lower kernel owns immutable row
segments, owner-scoped indices and borrowed row and value views. The layout
SHALL validate schema, length, alignment and zero padding before access.
`RowSchemaId` SHALL be opaque and issued by the validated layout. `RowRef`
SHALL be obtainable only through a schema-bound owner view or a checked import
that validates schema identity, exact length, alignment, and padding; raw
bytes SHALL not be relabeled as another schema. A field handle SHALL retain
the schema owner that resolved it, including at every nested record or tuple
boundary. Segment IDs and slices SHALL be owner-scoped; variable values SHALL
be resolved through their owning immutable segment table rather than assembled
from an unrelated location and payload.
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
Context-dependent references, origins, variants, and dynamic values SHALL
carry or resolve through the checked model and family that define them. A
value selector or nested field ordinal from one schema SHALL be rejected by
another schema even when both rows have the same physical length.
The layout constructor SHALL reject unsupported domains explicitly. Encoding
fills a caller-owned buffer. Each indirect field names a checked segment,
offset and length. Its value view borrows the immutable segment for the visit.
Resolve the declared tag before consuming variant data. An absent value has
a distinct presence bit and a zero-filled reserved payload. Empty collections
and present zero values retain their own codes. Interning SHALL return an
owner-scoped compact index without a per-handle lock. The arena releases
segments only after their last borrower and retained history owner finish.
No visit requires restoration from a donor object.

The semantic layout SHALL expose these consumer operations:

```rust
fn field_id(
    &self,
    population: &DeclarationKey,
    object: &ObjectReference,
    field: &DeclarationKey,
) -> Result<FieldId, RowLayoutError>;

fn apply_updates(
    &self,
    parent: RowRef<'_>,
    updates: &[RowUpdate<'_>],
    out: &mut RowBuffer,
    bounds: &Bounds,
) -> Result<(), RowLayoutError>;

fn with_segment<R>(
    &self,
    location: SegmentSlice,
    visit: impl FnOnce(&[u8]) -> R,
) -> Result<R, ModelRowError>;

fn intern_value(&mut self, value: ValueRef<'_>) -> Result<SegmentSlice, ModelRowError>;
```

`apply_updates` SHALL apply the complete ordered update list to the borrowed
parent in one layout operation, preserving creation, removal, presence,
variants, and canonical padding. The production `PackedLayout` SHALL implement
`RowLayout`, including checked field resolution and borrowed nested traversal.
`SchemaRows::equivalent` SHALL compare exact schema compatibility and semantic
contents, resolving indirect values through each owner; it SHALL not compare
owner-local segment or row indices.

For canonical state identity, C3 SHALL bind the model's semantic key writer
to the prepared C1 schema and original key policy. The writer SHALL read
object membership, the active variant, and complete typed values through C1
loans. Root admission, reached-row key limits, retained-key comparison and
selected state-key materialization SHALL use this same projection. Projection
to a caller's canonical sink SHALL preserve a C1 layout error or original
request stop even if the sink has already observed unequal bytes.

### C2. Discovery

C2 SHALL look up a borrowed full key before any retained copy. Its generic
admission transaction and ordinary FIFO share the exact-index layer in
`fsl-eval-kernel`. Checked C3 loans stay in the evaluator. Engine-specific
work selection, spill implementations and settlement stay above that layer.
One owner publishes only the contiguous ready prefix in original root and
canonical parent and edge order. New insertion atomically publishes key,
stable product ID and immutable predecessor. A repeated key returns the same
ID and leaves its predecessor unchanged. A root records its original ordinal.
A child records parent ID, action occurrence, choice, origin delta and any
inverse permutation needed for a concrete witness. Dense, sparse and spilled
stores SHALL visit in discovery order, pin spilled data only during borrowed
access, and retain history through witness selection. Failure publishes no
partial entry. Approximate fingerprint completion cannot prove closure.

`StoreProductStateId` SHALL be opaque and store-scoped. The store SHALL construct
predecessors from an admitted root stream or an already-published parent and
producer-issued transition occurrence; callers SHALL not submit arbitrary
parent IDs, roots, or ranks as if they were validated. Discovery SHALL probe
the borrowed candidate before calling its retained-key constructor. A spill
read failure SHALL be an error, never a missing key. Key and predecessor
visitors SHALL lend from the store for the callback lifetime and preserve
stable discovery order.

The store SHALL expose a typed `lookup_by(fingerprint, equals_retained)`
operation: the supplied fingerprint selects candidate IDs, while the
fallible comparator decides each candidate by complete typed retained content.
A fingerprint match alone is never a Hit. Lookup can therefore resolve
collisions exactly without materializing a retained key. Store-owned
publication methods SHALL accept an authenticated producer loan and an
owner-bound miss callback; the callback runs only after exact lookup reports
absence, and its retained key, stable ID, predecessor, and any required row
custody are published atomically. Root and checked-step callbacks preserve
their producer-issued root ordinal or parent/occurrence binding. Synthetic
and alias callbacks require their product/reduction issuer and authenticated
source context. No caller-supplied projection or unrelated key/row pair is a
publication authority.

Edge append SHALL preserve duplicate occurrences, labels, and self-loops.
After the full parent-finding preflight, each contiguous ready page may
publish its state IDs and required edges in parent/page order without waiting
for the whole parent to be staged. A published page's children remain
ineligible for FIFO expansion until all pages and required terminal/stutter
edges commit and the parent closes. An open edge range remains unreadable
until that close. A later page failure preserves the committed prefix but
leaves the search incomplete, releases no children from the parent, and
leaves its range unreadable.

### C3. Actions

A prepared relation SHALL bind each checked subject, layout and relevant
semantic environment once. It SHALL prepare the receiver, argument domains and
ranks, guards, simultaneous writes, residual choices, labels and provenance.
Bind each selected claim independently and keep its stopping obligations.
Each operation and expression SHALL select direct, compiled or exact
evaluated instructions using its checked identity and typed capability
assessment. A missing proof of totality, applicability or representation
SHALL retain the guarded exact read at that site. Preserve short-circuit
order and demanded reads. Read all pre-state operands from the immutable
parent. Solve anchored writes and enumerate only the residual domains.

The prepared relation SHALL issue an opaque candidate identity bound to its
model, session, parent visit, operation, receiver universe, and argument
domain. `StepRef`
and its origin custody SHALL be created by that relation as one occurrence;
public fields SHALL not permit a caller to combine a post-state from one
candidate with the operation or origin of another. Interpreted occurrences
SHALL use the same prepared-relation owner as compiled occurrences.
`StepRef::is_successor_of_context` SHALL authenticate the parent-role
`ObservationContext` using its sealed relation and visit, original canonical
row loan, and publication ordinal. A separately issued context for the same
row and ordinal SHALL fail authentication. The visit authority SHALL stay
private to the producer.
Step each demanded occurrence once from the borrowed parent and complete
observation context. Preserve its candidate rank and original occurrence
independently of emitted and committed edge ordinals, including equal
occurrences. Each step lends the complete canonical post-state row, operation,
receiver, ordered arguments and ranks, selected result, frame choice, effects
and origin delta. A sink can probe the row before copying or decoding.
The producer SHALL lend the original mutable `EvalContext` to the sink for
the duration of each event callback. The callback SHALL observe the
producer-issued `StepRef` and this context together. `SuccessorSink` SHALL
declare an associated error type that can represent `ExpansionFailure`, and
`ActionKernel::expand` and `execute_choice` SHALL propagate that sink error
without erasing it. A row-key consumer SHALL use `RowKeyExpansionError` to
preserve the complete `RowLayoutError`, including its stable code and any
original stop, alongside ordinary key and expansion failures.
When native action execution fails, C3 SHALL pass the original
`NativeExpansionProviderStop` to the sink's error projection and return that
error. The ordinary safety sink SHALL preserve its provider category and
source ordinal for settlement. A sink without a native-provider error case
SHALL project the category to a stable internal fault. This failure travels
through the error channel before the next occurrence. It supplies no finding,
disabled position or completed parent.

A prepared packed position SHALL distinguish a false precondition, a false
postcondition after an enabled precondition, and an enabled occurrence with its
complete checked post row. C3 uses this distinction to charge the original
invocation and candidate positions. The provider supplies the result once.

During preparation, `NativeScalarPositionExecutor::supports_position(&self,
canonical_index: u32) -> bool` SHALL report whether the packed executor can
implement that canonical position. Executors with complete coverage default to
`true`. Every position in the plan retains its owner-verified transition key and
checked operation, receiver and argument binding. The cursor SHALL bind the
exact instructions for an unsupported position and step them in the same
cursor and order as supported positions. The cursor SHALL call the packed
executor only for positions it admitted during preparation. The prepared
executor evaluates one position at a time. The C3 cursor owns traversal,
ordering, and delivery for the complete relation.

By default the sink observes individual disabled positions. A sink MAY
decline these observations. The cursor SHALL still charge any proved range
of disabled positions against the original candidate limit before advancing,
and SHALL preserve cancellation, enabled occurrences, findings and failures.

```rust
trait SuccessorSink {
    type Error: From<ExpansionFailure>;
    fn observes_disabled(&self) -> bool;
    fn preflight_complete(&mut self, eval: &mut EvalContext<'_>)
        -> Result<(), Self::Error>;
    fn native_provider_failure(&mut self, stop: NativeExpansionProviderStop)
        -> Self::Error;
    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), Self::Error>;
}

trait ActionKernel {
    fn expand<S: SuccessorSink>(
        &self,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        scratch: &mut ExpansionScratch<'_>,
        sink: &mut S,
    ) -> Result<ExpansionSummary, S::Error>;
}
```

#### Occurrence cursor and consumer projections

`ActionKernel` is the prepared stepping boundary. Its exhaustive operation
`expand`, grouped visitation and `execute_choice` SHALL use one resumable
occurrence cursor implementation. A protocol or external subject may supply
its own primitive operations through these events. Ordinary model frames use
the prepared relation's shared execution.

A cursor is opened for one authenticated parent visit and its complete
observation context. Its owned continuation records the next unfinished
invocation or residual choice, original ranks, and the findings and ordering
progress required to resume. It SHALL be scoped to the issuing relation,
parent visit and request. Each advance receives fresh loans of the original
parent and observation, its mutable evaluation context and caller-owned
scratch. A mismatched loan SHALL be refused before delivery. No row, scratch
or mutable evaluation context borrow crosses a suspension. Retained data uses
the checked owner APIs and remains charged to its live owner.

The cursor's lending operation has this shape. The cursor and its projection
are issued by the prepared relation. The projection determines which events
are demanded without giving ownership of semantic enumeration to the caller.

```rust
fn advance<E: From<ExpansionFailure>>(
    &mut self,
    parent: RowRef<'_>,
    context: &ObservationContext<'_>,
    eval: &mut EvalContext<'_>,
    scratch: &mut ExpansionScratch<'_>,
    visit: impl for<'step> FnMut(
        OccurrenceEvent<'step>,
        &mut EvalContext<'_>,
    ) -> Result<VisitControl, E>,
) -> Result<CursorProgress, E>;
```

`OccurrenceEvent` lends the original occurrence, its typed disposition and
the checked step, evidence or group information applicable to that event.
The grouped projection can open an invocation, lend its alternatives in
order and close it without retaining them all at once. `VisitControl` permits
bounded suspension at a resumable position. `CursorProgress` distinguishes
suspension from completion and carries the enabledness and completion
information established by the cursor. The exhaustive and selected operations
deliver their existing `ExpansionEvent` and `ExpansionSummary` through
`SuccessorSink`. The grouped operation preserves the checked group and
draw contract. A stop or visitor failure travels through the error channel.

The projections of that cursor have the following obligations.

| Projection | Delivery |
| --- | --- |
| Exhaustive | Visit every demanded invocation and residual candidate in the original semantic attempt order. Lend disabled positions and typed findings as applicable. Deliver every enabled occurrence, including an explicit self-loop, in canonical edge order. Preserve duplicate source occurrences. |
| AllResults | Lend each accepted result of each demanded frame candidate as its own checked step. Preserve self-loops and multiple results that lead to equal post rows. |
| Grouped | Lend each checked invocation with its ordered alternatives, including an empty group. Preserve original argument and choice ranks. For a weighted draw before outcome resolution, lend the unresolved weighted alternatives and their occurrence multiplicity as specified below. Apply the same parent finding barrier. |
| Selected | Authenticate the selected occurrence against its issuing visit and binding. Consume its checked result or resume the prepared occurrence directly. Preserve its original rank, label, effects and origin. Do not independently enumerate its siblings or make another draw. |

#### AllResults projection

The prepared `BorrowedRelation` SHALL issue AllResults through the same
occurrence cursor and `SuccessorSink` as ordinary expansion. The consumer
supplies the issuing parent's row and observation together with the original
mutable evaluation context and scratch.

```rust
fn expand_all_results<S: SuccessorSink>(
    &self,
    parent: RowRef<'_>,
    context: &ObservationContext<'_>,
    eval: &mut EvalContext<'_>,
    scratch: &mut ExpansionScratch<'_>,
    sink: &mut S,
) -> Result<ExpansionSummary, S::Error>;

// On StepRef.
fn result_rank(self) -> NativeRank;
```

Each enabled step SHALL retain the selected result and its original rank in
the checked result domain. A resultless step has no result rank. The result
rank forms part of the sealed occurrence identity. Several accepted results
can share the same original candidate ordinal and each is lent separately.
Canonical delivery compares transition bytes and post-key bytes, then the
original occurrence order, including result rank within the same candidate.
The result rank does not renumber candidates or replace their semantic charge
points. The existing findings barrier applies to the complete parent.

Each step SHALL authenticate against the exact issuing parent context. The
producer's successor observation SHALL expose that step's original pre-state,
post-state, result and binding together. A caller SHALL NOT infer the result
occurrence or reconstruct its observation from a retained post row.

Suspension for bounded delivery is distinct from completion or failure.
Resume the unfinished cursor when output drains. Preserve already established
findings, choices, draws and original ranks. If the aggregate checked
decision, result or diagnostic descriptors of an unordered group exceed
builder capacity and a minimum working page fits, the cursor SHALL use
exceptional bounded reselection from the original ranks. It MAY re-execute
deterministic pure prepared instructions. It SHALL preserve the established
findings and their priority, and SHALL NOT repeat a provider call, issue a
finding again, charge a semantic attempt again or draw again. Preparation
SHALL use canonical generation, bounded ordered staging or resumable runs
where applicable. A migrated caller SHALL eliminate unconditional scan and
replay.

#### Weighted group loan

The prepared relation SHALL lend weighted groups through the same cursor.
Each loan is bound to the original request, parent observation, visit,
operation and group occurrence. It lends the checked choice positions in
their original order, with argument and choice ranks, exact rational weights,
and occurrence multiplicity. Equal values, labels or final rows SHALL
preserve the multiplicity of their source positions. A consumer can retain a
selected position only through a producer-issued choice bound to that loan.

When the profile draws before resolving the outcome, the loan SHALL expose
the checked weight and selection identity before running the outcome's
prepared instructions. After the profile's demanded enabledness checks, the
existing typed seeded or recorded draw source selects the position in the
original support. The cursor SHALL authenticate the selection and resolve
only the selected position. The chosen weight, original draw identity and
typed outcome stay together, including on rejection or failure. Outcome
resolution SHALL NOT discard or renormalize other positions before the
draw, substitute another position, or consume another draw on resumption.
The profile's empty and singleton rules still govern whether a draw occurs.

For each demanded draw occurrence the cursor SHALL lend one authenticated
parent-scoped notification before resolving or delivering any of its posts.
The notification is required when the checked post count is zero. The loan
preserves the original action, scheduled and draw identities, the typed
transition and original random values, the exact conditional rational mass,
and the post count. Where the profile supplies rewards, elapsed values or a
region identity, lend those original readings with the same draw.

Every enabled `StepRef`, including duplicates and self-loops, SHALL be lent
with its matching weighted loan. The consumer forms the full product key
from these scoped loans and resolves the retained destination only after C2
admits that key. A draw or pending-range handle SHALL NOT own an unadmitted
post. Resume pending ranges through the issuing parent cursor with their
original ranks, authenticated aliases and provenance. The consumer uses the
existing checked product admission capability for retention.

Exact enumeration can demand the weighted outcomes through the same grouped
loan. It SHALL consume no random draw and lend each resolved occurrence with
its exact weight and original multiplicity. The weighted engine owns
probability aggregation and selected-workload scheduling. The shared cursor
owns occurrence selection and checked post resolution, and the parent
finding barrier still precedes child publication.

#### Parent findings, order and charge points

Resolve all applicable parent findings before admitting any child of that
parent. Preserve their original transition, candidate, clause and occurrence
order, with undefined ahead of refusal for the parent's disposition.
Distinguish false preconditions, rejected postconditions, undefined,
refusal and provider failure. A provider fault remains an execution failure.
The producer SHALL call `preflight_complete` once for a parent after its
findings are resolved. Direct delivery requires proof that findings are
settled and that emission order is canonical. Otherwise retain bounded
owner-checked deltas and diagnostics or resume ordered delivery through the
same cursor.

Canonical delivery compares unsigned canonical transition bytes, canonical
post-key bytes on ties, and the original occurrence on remaining ties. Check
original key-size limits with a safe bound or checked length computation when
serialization is omitted. Candidate rank and semantic charge points remain
those required by the model and request, independent of this delivery order.
An ordinary safety consumer applies the horizon before charging an enabled
transition and counts duplicates and self-loops. C2 owns storage admission and
publication. The engine owns its semantic search charges and scheduler.
Private execution or staging SHALL neither consume committed search charges
nor publish speculative findings. Only a complete parent can close its edge
range.

#### Original admitted roots

One prepared relation SHALL lend each original admitted initial state through
the following operation, independently of compiler selection.

```rust
fn with_admitted_root<R>(
    &self,
    initial: &ModelSimState,
    ctx: &mut EvalContext<'_>,
    publish: impl for<'loan> FnOnce(
        AdmittedRoot<'loan>,
        &mut EvalContext<'_>,
    ) -> Result<R, RowKeyExpansionError>,
) -> Result<R, RowKeyExpansionError>;
```

C2 SHALL consume the original initial stream once in order, including its
empty case and typed intake failures. Preparation on the first root SHALL
neither lose nor duplicate it. The same relation SHALL serve every root
and successor. C3 SHALL verify the supplying model, initial-state provenance,
schema, complete payload directory and original request limits before
invoking the publisher exactly once. A failed admission SHALL invoke no
publisher and preserve the typed error.

Only C3 SHALL construct an `AdmittedRoot`. Its `discovery_key()` identifies
the issuing relation. Its `row()` lends the complete C1 row for this call.
C2 owns root ordinals, duplicate probes, retention and first predecessors.
It MAY skip findings for a duplicate. The publisher receives the original
mutable request context for canonical key projection and predicate evaluation.
On a new root, `visit_findings(ctx, visit)` consumes the loan and reports
findings in their original order with that root's own anchor. The alternative
`first_finding(invariant, ctx)` consumes the same loan and preserves the first
matching violation or undetermined reading. Both finding operations SHALL use
the original request context. A visitor or publisher failure SHALL propagate
without retry or admission of a later root. The publisher's error channel
SHALL carry failures from canonical key projection, preserving the exact
`RowLayoutError` code and original stop when present.
Neither the row nor the deferred visitor may escape the callback.

#### Selected step operations

The producer SHALL also support these consumer operations without repeating
candidate enumeration:

```rust
fn retain(&self, owner: &mut RowOwner) -> Result<RetainedStep, ExpansionFailure>;

fn execute_choice<S: SuccessorSink>(
    &self,
    choice: BoundChoice<'_>,
    context: &ObservationContext<'_>,
    eval: &mut EvalContext<'_>,
    scratch: &mut ExpansionScratch<'_>,
    sink: &mut S,
) -> Result<ExpansionSummary, S::Error>;

fn visit_effects(
    &self,
    visit: impl FnMut(BoundEffect<'_>) -> Result<(), ExpansionFailure>,
) -> Result<(), ExpansionFailure>;

fn encode_transition(&self, out: &mut RowBuffer) -> Result<(), ExpansionFailure>;
```

`retain` SHALL use the producer's checked candidate adoption path and return a
custody handle bound to the session and candidate. Choice execution SHALL run
only the authenticated selected position. Exhaustive enumeration consumes no
draw. An ordinary group with a single legal alternative consumes no draw.
Weighted groups preserve the original support's deterministic choice rules.
Seeded and recorded choices SHALL share the existing `RecordedDraws`
choice-position and weight interpretation through a typed draw source. Parent
preflight completion SHALL be delivered before discovery admissions, including
ordered continuation for oversized parents.

### C4. Predicates

Bind only the readings demanded by the consumer. Bind each applicable checked
clause occurrence and conforming receiver in semantic order. A direct,
compiled or interpreted predicate SHALL receive the same
binding, phase, predecessor, candidate, result, choice, observation history,
clock selection and constraint context where applicable. Preserve exact
arithmetic, comparison domains, definedness and short-circuit precedence.
Read the selected predicate once at its actual position. Return true, false,
undefined or refusal with the original checked occurrence, receiver and
source locus when present. Preserve the existing typed details needed to
report the finding or select its witness without rereading the clause.
Execution failure escapes separately. A product-dependent or step-dependent
reading SHALL run at its own observation, including repeated rows. Reuse by
row requires a proven state-local read under the same complete relevant
owner-bound context.

Ordinary invariant checking SHALL select the C4 reader independently of
packed action coverage and read the selected invariant at its demanded
observations.

An `ObservationContext` SHALL be created by one prepared model and carry an
opaque owner shared by its current rows, pre-state, checked operation binding,
receiver instances, result, choices, ordered history, clocks, and relevant
constraints. It SHALL provide checked selectors:

```rust
fn pre_state(&self) -> Result<RowRef<'_>, ObservationError>;
fn binding(&self) -> Option<BoundActionRef<'_>>;
fn historical(&self, occurrence: &OccurrenceKey, offset: u64)
    -> Result<Observation<'_>, ObservationError>;
fn clock(&self, declaration: &DeclarationKey) -> Result<ValueRef<'_>, ObservationError>;
fn visit_predicates(
    &self,
    row: RowRef<'_>,
    phase: ObservationPhase,
    visit: impl FnMut(BoundPredicate<'_>) -> Result<(), ExpansionFailure>,
) -> Result<(), ExpansionFailure>;

fn read_predicate(
    &self,
    predicate: BoundPredicate<'_>,
    context: &ObservationContext<'_>,
    eval: &mut EvalContext<'_>,
) -> Result<PredicateReading, PredicateReadFailure>;
```

Historical and clock selectors SHALL reject foreign occurrences and owners.
Predicate visitation SHALL select every applicable clause and receiver over
actual model membership in semantic order. The prepared reader authenticates
the bound predicate and its context together. Its result carries the
available original observation and locus with the reading. Its error
channel preserves the original typed admission or execution failure.
Reuse of a reading SHALL require
the same complete owner-bound context; equal row bytes alone are insufficient.
When an untimed borrowed relation reads a selected historical occurrence, it
SHALL use that occurrence's row, predecessor and original binding. The
untimed borrowed relation SHALL decline models that require a timed
valuation. Clock-dependent predicates SHALL use the timed predicate route
with its checked clock valuation.

#### Activation and captures for discrete products

`BorrowedPredicateReader` SHALL lend activation and capture evaluation to the
consumer at its authenticated observation, including before any atom read.
The reader SHALL authenticate the prepared clause, model instance and
observation under the same owner and relevant binding and phase.

```rust
fn read_activation(
    &mut self,
    prepared: &PreparedClauseLetters<'_, '_>,
    instance: &ModelInstance,
    context: &ObservationContext<'_>,
) -> Result<AtomReading, BorrowedPredicateError>;

fn read_captures(
    &mut self,
    prepared: &PreparedClauseLetters<'_, '_>,
    instance: &ModelInstance,
    context: &ObservationContext<'_>,
) -> Result<(CaptureReading, Vec<Value>), BorrowedPredicateError>;
```

Read capture initializers in declaration order with the values established
by earlier initializers. Evaluate an initializer even if its value is unused.
Return the established values from that evaluation with the original capture
reading. An undefined initializer preserves its named cause and the values
established before it. Activation and capture reads SHALL preserve the typed
`AtomStop` for evaluation failures and retain observation admission failures
in the error channel. Successful readings and their values may be retained
without re-evaluating the original occurrence.

#### Scoped materialized reads for state graphs

For a state-graph predicate or terminal read that requires a `ModelSimState`,
`BorrowedRelation` SHALL materialize the demanded observation under its owner.

```rust
fn with_materialized_observation<R, E: From<ExpansionFailure>>(
    &self,
    context: &ObservationContext<'_>,
    eval: &mut EvalContext<'_>,
    read: impl FnOnce(&ModelSimState, &mut EvalContext<'_>) -> Result<R, E>,
) -> Result<R, E>;
```

The relation SHALL authenticate the original root, parent or successor
observation before lending a transient state with exact typed values and
original origin metadata. The C2 graph store SHALL privately hold its
relation-scoped origin publisher. A novel root, successor or synthetic alias
SHALL validate and reserve its custody before C2 publication. Only a committed
position SHALL append custody, in C2 discovery order, with the publisher
assigning the ordinal through an infallible commit. Comparison hits and
abandoned reservations SHALL leave the publisher unchanged. Equal model rows
may carry different origin metadata. A synthetic alias SHALL reuse custody
from an earlier occurrence with the same publisher and C1 row, under its
own new ordinal. Reopening a retained graph parent SHALL authenticate its
publisher, committed C1 row, and C2 ordinal together.
The callback SHALL receive the original mutable
evaluation context. Preserve the predicate's or terminal's checked position
restrictions and typed outcomes. Authentication or materialization failure
SHALL reach the error channel before the callback. Callback failure SHALL
propagate unchanged.

The general row representation SHALL preserve the difference between an
omitted population and a listed empty population in exact C1 identity,
action observations, and materialized reads. Creating a member of an
omitted population lists it. Deleting the last member leaves the population
listed. Listed relationship extents SHALL preserve their checked identity,
completeness, and instances with endpoint positions in the same row
identity and observation. Deleting a member removes the instances incident
to that member and leaves the extent listed.

State-graph stepping SHALL use the shared general C3 cursor. This C4 read
SHALL neither select nor enumerate actions, replace a producer-issued step,
or restart the request through a materialized explorer. C5 SHALL schedule
reads at their demanded positions and make terminal decisions only after
the parent findings and actual enabledness are established.

### C5. Products

The engine kernel SHALL admit zero, one or many ordered initial and successor
positions through borrowed visitors. A position combines its concrete row
with the entire consumer component defined above. Preserve branching,
duplicate edges and all applicable bindings, residuals, horizons, fairness,
ordered copies, aliasing, alignment, hidden candidates, scheduler choices,
objective state, exact weights, rewards, zones and clock history. Specialists
own their mathematics. TL consumes its own discrete input and imports no FSL.
FR-127 owns C6 settlement and witness reconstruction.

FSL SHALL derive the discrete TL program from the admitted checked clause.
Preparation SHALL associate TL atom slots with the original checked `holds`
occurrences once. One authenticated C4 visit SHALL cover the guard, capture
initialization and the current atom cells that TL requests. A continuing lane
uses its original captures. A property with no atom slots still authenticates
its observation. TL SHALL request each demanded slot at most once per visit.
TL uses its retained state for historical reads and supplies its own false
extension cells.

C4 SHALL supply known Boolean cells or retain the original typed diagnostic
for a blocked demand. Genuine execution failures SHALL abort immediately.
TL can complete independent demands after a semantic blockage. When the
visit is blocked, FSL SHALL settle only its demanded diagnostics in checked
occurrence order. The first undefined reading remains pending. A checked read
error or semantic incompleteness prevails at its occurrence. An ordinary
refusal ends settlement with the pending undefined reading if one exists.
The settled failure retains its original occurrence, receiver and locus.
Checked loop admission SHALL authenticate the exact target and closing visit
under the same position loan. C5 SHALL release that loan before offering
owned branches for publication. A failed TL visit publishes no branches.

The digital-clock and zone claim engines SHALL supply their checked atom
table to the same C4 position reader over the timed producer's materialized
observation. This read SHALL preserve guard, applicable captures and atom
order, with the original stop or first undefined locus. The timed engines
own delay, divergence, their clock and zone operations, and symbolic
property edges. A disconnected timed letter reader fails the position
before the engine takes a property edge.

Each `PreparedProduct` SHALL own its property-machine identity and issue every
position handle. A product SHALL validate all ordered model-row owners and its
property state before insertion. Product position identity SHALL not be
assembled by pairing local residual, scheduler, zone, witness, or binding
indices from unrelated machines. Multi-row products SHALL preserve tuple
order and permit a model component that is an ordered row tuple. Initial and
successor visitors SHALL allow zero emissions as a successful result.

Product advancement SHALL retain product-owned edge information separately
from position identity. The successor sink SHALL emit a property state and
its edge data in order; initial emission remains separate. Products SHALL
provide `finish_parent` for completed raw enabledness, deadlock, and synthetic
stutter decisions, and `classify` for terminal observations and acceptance
conditions when their mathematics requires those readings. These operations
SHALL preserve duplicate edges and the complete context owner.

For a refinement position, the complete typed remainder SHALL retain every
future-relevant component alongside its ordered concrete-row tuple: the
abstract row or canonically state-key-sorted hidden abstract candidate set,
refinement history values, mapping/alignment identity, and enabled protocol
configuration when the concrete subject is a protocol. Candidate visitation
SHALL preserve the refinement's canonical order. Equal visible concrete and
abstract rows with different history, mapping context, candidate keys, or
protocol configuration SHALL remain different positions. Candidate step
occurrences are ordered edge payloads, not additional identity for an equal
candidate set. Product identity SHALL NOT substitute an abstract row's local
ordinal for its owner-issued identity.
FR-142's first bad mapped step, initial coverage, stutter rule and FR-143's
fairness obligations remain authoritative; complete raw model enabledness
precedes product filtering, terminal stutter is emitted before parent close,
and SCC/lasso readers see only the closed ordered edge range.

When a checked protocol product supplies a bounded-profile lasso, its C5
producer SHALL provide an opaque `CompleteLoopObservation<'a, Request, Edge>`
bound to the original checked request and exact nonempty ordered loop,
including its closing edge. Its optional
`ZeroCountProtocolAdmission<'a, Request, Edge>` SHALL be present only when the
checked request authorizes that whole loop and the checker verifies that each
loop edge contributes zero count. The shared temporal checker in
`fsl-eval::temporal` SHALL own the sealed issuer and verify the original
request and complete loop before issuance. Replay and product adapters
SHALL use this owner through the same types re-exported by the engine kernel.
For the selected bounded EN-1 protocol witness, the shared checker SHALL
reconstruct the ordered stem and loop through real protocol expansions,
match every recorded post key, and confirm the item's cycle key closes.
The product SHALL retain the selected branch's original TL entry state and
authorize its closing visit with the issued transition and that transition's
own child observation. FR-217 SHALL issue its own admission after independent
reconstruction and scheduler checking.
Its private request and edge binding SHALL
prevent substitution of another request or loop. A consumer SHALL require the
admission for the protocol exception and SHALL NOT infer it from an edge's
uncounted flag. The TL boundary SHALL map the checked admission into TL-owned
types and SHALL continue to refuse ordinary bounded lassos. TL production
code SHALL NOT depend on FSL.

## Simulation and sampling on the shared runtime

Each migrated caller SHALL use the C3 stepping boundary and C2 state store
for root and successor admission. Ordinary exhaustive simulation uses the
shared FIFO. Seeded walks, statistical sampling and guided testing own their
path and selection policies. A repeated visit can reuse a physical row while
retaining its original path position, occurrence and provenance. Move each
public caller with its settlement and remove its superseded stepping and
storage path in the same change.

Qualify exhaustive simulation with a converging fixture whose duplicate
roots, self-loop and alternate parents exercise first provenance. Where the
caller implements parallel or spill execution, run the same fixture serially
and in parallel, and in memory and with forced spill. Record route and storage
mode. Compare canonical discovery order, first predecessor, retained
occurrences, findings and settlement across those runs. Where reported,
compare the ordered bounded frontier and retained tree leaves as well.

Enabled transition facts can be shared only under the same checked relation
owner and complete demanded observation context. Include pre-state, bindings,
history, clocks, result and choice when they can affect enabledness or
effects. A context-free cache entry requires preparation to establish which
observations are irrelevant. A row match alone does not establish that proof.
Only complete groups can be reused as complete. Disabled positions, empty
groups, undefined readings, semantic refusals and provider faults retain
their typed dispositions.

At cutover, exercise the migrated caller with an A–B–A observation sequence
over equal physical rows and distinct demanded provenance. Check that the
first context still produces its own facts after visiting the second. For
equal-label and equal-target checked occurrences, verify custody through the
selected path as well as exhaustive enumeration using the same stepping
boundary.

Exhaustive traversal consumes no draws. A selected walk uses canonical
groups and the caller's existing typed weights and draw source. Equal labels
and post keys retain distinct authenticated occurrences and their original
choice ordinals. The generic FR-101 transition system continues to coalesce
identical untagged edges under its own contract.
An empty or singleton choice consumes neither a record nor a choice index.
For other choices the recorded source checks the original coordinates and
the selection determined by the exact weights. The selected instruction
applies once to its immutable predecessor and returns the complete row,
effects and findings to the caller. Cursor resumption preserves the next
occurrence and draw position.

The statistical engine retains its workload and scheduler weights, trace
index mapping, inference, and witness policy. Commit samples in logical
test and trace order under FR-191 and FR-1073. Speculative work after the
decision or retained stop cannot affect the committed prefix, estimates,
or witnesses. Store reuse does not merge repeated sample observations.

## Protocol exploration on the shared runtime

Each migrated protocol caller SHALL use C3 for checked primitive transitions
and C2 for admission, row retention and publication. Ordinary reachability,
step-view discovery and the pending-delivery scan use the shared FIFO.
Ordinary protocol checking publishes its roots and successors through the
same ordered publisher, with its protocol product and settlement rules.
At each caller cutover remove its displaced queue, admission, root handling
and memory/spill implementations. Protocol message queues and weak-memory
buffers are part of model state. The search FIFO carries pending work.

Keep the caller's FR-205 identity policy. Concrete reachability retains
delivery identity and the full state. A projected step view uses its checked
cycle-key equivalence, including memory state and the observer's demanded
distinctions. Keep the occurrence and target of each edge, even on a hit.
Exact transitions carry their checked evidence. The projected view retains
its labels and uses the existing independent lifting and replay rules.
First discovery keeps the original parent and root provenance. Publish only
the contiguous eligible prefix in canonical frontier order, even when
workers finish out of order.
Preserve reported bound frontiers and the typed precedence of findings,
refusals and cuts. The step view refuses when closure is incomplete.

The pending-delivery scan retains enough state and ancestry to return the
first FIFO witness of an enabled Finish with an outstanding exactly-once
obligation. Retain the original delivery and the path to its enabling
state. Ordinary deadlock and clean closure keep their own criteria.
FR-896 governs the join with the primary result. A cut or storage failure
retains its cause, including when no witness was found in the admitted prefix.
Independent witness replay remains separate from production discovery.

Realizability retains its canonical depth-first play tree, root and
successor ordinals, history observations and terminal leaves. Distinct plays
can share a physical row. Retain their separate logical nodes and paths even
when their current row and role observation are equal. Strategy decisions
still group by the existing role-specific history equivalence. A distinct
history that reaches the same row may require a distinct observation class.
Keep the existing horizon, play bounds, first losing play and original
evidence under FR-571 and FR-891.

Protocol history diagnostics keep their own normalized configuration
equivalence, including live controls, message and delivery distinctions,
queue context and correlated producer evidence when required by the checked
protocol. Use that normalized equivalence for visited membership in C2.
Preserve the evidence that distinguishes a recurrent return, a pending
obligation and terminal closure. A queue-local match with different
observable message identities remains insufficient to certify a history
recurrence.

Qualify each public protocol caller with a receipt identifying the stepping
and store route it executed. Where available, exercise serial and parallel
workers, reverse completion on a competing frontier, and both in-memory and
forced spill storage. Compare discovery and edge order, first provenance,
reported frontier, conclusions and witness replay. For realizability compare
the play leaves, observation classes and selected counterexample. Include
a one-below closure limit and an early storage refusal as separate typed
outcomes.

## Ordered publication for worker and reduced clients

The migrated callers SHALL use C3 for checked expansion and enforced reads
and C2 for shared ordered admission. Retire the displaced batch producer
and discovery path when their last live callers move. A worker may expand
an immutable parent into bounded private output with worker-local scratch.
One publisher consumes the contiguous eligible FIFO prefix. It resolves
parent findings before admitting children, applies semantic search bounds
in order, assigns discovery identities and retains first provenance.
Within each parent it preserves unsigned canonical transition bytes, post
key bytes and original occurrence order. Later completion, cache hits and
spill do not replace the first committed predecessor.

Reserve bounded staging, merge workspace and descriptor capacity before
dispatch. The earliest uncommitted parent SHALL have a progress path with
capacity that later parents cannot exhaust. When an early parent exceeds
one batch, the coordinator can execute or drain it incrementally in the
same occurrence order. Later work waits privately under backpressure.
The publisher settles a failed parent or child at its canonical position
and discards the uncommitted suffix. Search-bound stops preserve their
semantic bound and retained prefix. Cancellation, resource failure and
worker faults retain their own typed disposition without requiring the
same polling or physical stop point across routes.

When symmetry applies, the publisher uses the canonical product key under
the admitted group and stabilizer before lookup or freshness checking.
Retain the inverse transform of the committed predecessor and of each
retained edge used in a lasso so the witness replays on the concrete
subject. When partial-order reduction applies,
derive full enabledness and dependency, visibility and fairness information
before selecting an ample set. A pruned edge cannot establish deadlock.
Recheck the FR-156 revisit proviso against the shared store at the
parent's publication turn, including states discovered by earlier parents
at the same depth. If a prepared choice has become invalid, apply FR-156
to the now-current discovered set, including full expansion when no
proper ample set is valid. Worker-local freshness is provisional.

Qualify public exact Commit n=12 and n=14 at 1, 2 and 4 workers. Require
539,634 states and 4,844,412 transitions at n=12, and 4,815,738 states and
49,702,544 transitions at n=14. Compare ordered planted witnesses with the
serial result. Record complete wall time, peak RSS and scaling relative
to one worker.
A qualification control SHALL observe actual concurrent execution at
widths 2 and 4 on a broad level, independently of the requested setting.
Exercise a delayed earliest parent with later staging full and an
oversized result. Require completion or a typed stop. For reduced clients,
compare the concrete witness and fairness result at the supported widths
under deterministic completion reversal, memory and forced spill. Verify
typed stops retain the ordered committed prefix. Include a later parent
whose proposed ample successor becomes known when an earlier parent
publishes.

## Compatibility and fallback

Implementations SHALL agree on values, errors, verdicts, findings, canonical
order, value-size refusals and semantic search-bound stops. Dispatch counts,
resource accounting, poll locations and operational stop points are
route-local. Before execution a typed capability decline selects exact
interpretation for the affected action or predicate. Unsupported request
semantics retain their named disposition. Per-site interpretation SHALL
preserve the exact first witness, semantic search stops and proof strength.

Preparation failures and execution failures SHALL return the existing typed
result for any semantic stop, finding, cancellation, deadline, physical
allocation failure or operational failure. The provider SHALL NOT restart or
switch to another execution path after such a failure or a partial result.
FR-1070's native exclusions remain in force until the relevant profile has
independent parity evidence and explicit admission. Unmoved callers retain
their existing exact paths and result contracts until their own cutover.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1097-AC-1 | For fixtures with equal concrete ModelRows but unequal refinement histories, fairness/property obligations, hyper aliases, alignments, joint property-machine states, or quantified witness-set configurations, preserve distinct ProductRow identities and match the canonical result of independent exact fixtures. | Test (TC-3319) |
| FR-1097-AC-2 | For identical complete observation and enabledness contexts, shared raw application enumeration yields the same ordered attempts, typed precondition outcomes, model-transition set, and retained product edges as independent generic expansion. False and undecided preconditions are not precondition-enabled; changing any enabledness-relevant context prevents sharing. Postcondition rejection preserves a true-precondition outcome but contributes no model transition; product-predicate rejection preserves a model transition but contributes no product edge. Fairness/deadlock consumers receive the FR-120 model-transition set before product filtering, including existing protocol-cut rules. | Test (TC-3319) |
| FR-1097-AC-3 | EdgeRange preserves canonical order, checked occurrence and label identities independently where present, typed synthetic terminal-stutter and stutter-closure identities, duplicate multiplicity, destination identities, and stable first-parent ordinals across worker schedules and compaction. | Test (TC-3319) |
| FR-1097-AC-4 | An expansion lease is released after its last visitor completes, including cancellation and visitor failure. A forced allocation failure during row or edge construction leaves no published partial range and releases every acquired lease. Interleaved requests have isolated worker scratch: cancellation or budget exhaustion in one request leaves another request's canonical result equal to its isolated run. | Test (TC-3319) |
| FR-1097-AC-5 | Structural property views go through the FSL facade and retain checked occurrence, binding order, definedness, and stop behavior. A typed native capability decline selects exact interpretation for that site before execution. Preserve the exact result, first witness, semantic search-bound stops and proof strength. Preparation or execution failures return their typed outcome without restart. Unmoved callers retain their existing execution and result contracts. | Test (TC-3319) |
| FR-1097-AC-6 | For each qualified consumer, independently checked fixtures agree on the canonical ordered stream, diagnostics, findings, value-size refusals and semantic search-bound stops. A visitor borrow cannot escape its owner or mutate owner state. | Test (TC-3319) |
| FR-1097-AC-7 | Borrow inline, fixed multiword and indirect values through owner-bound schema views. Reject a field, segment, reference, or row ID from another owner, including equal-length layouts with different schemas, and reject nonzero padding. Resolve and compare exact semantic contents across compatible owners, including variable-sized values, without equating local indices. | Interface inspection, owner-mismatch tests, and Rust compile controls |
| FR-1097-AC-8 | Forced collisions keep distinct keys. IDs and predecessor parents from another store are rejected. Duplicate roots, reordered worker completion and spill preserve first predecessor and discovery order; key and predecessor visitors are fallible and borrowed. A failed insertion publishes nothing and does not materialize an existing candidate. | Interface inspection, owner-mismatch tests, and Rust compile controls |
| FR-1097-AC-9 | An owner-bound loan preserves each admitted root, its complete row and its ordered findings across empty, duplicate and distinct roots. Foreign roots are refused before publication. Direct, compiled and exact evaluated sites use one cursor for exhaustive, AllResults, grouped and selected delivery. AllResults retains each accepted result rank at its candidate ordinal, including equal post rows, and authenticates that occurrence's pre-state and post-state. Resumption preserves duplicate occurrences, empty groups, ranks and draws without adding semantic charges. Every successor callback pairs a producer-issued `StepRef` with the original mutable `EvalContext`. Parent preflight establishes findings before child admission, with undefined ahead of refusal. `SuccessorSink` errors, including the exact `RowLayoutError` and optional stop inside `RowKeyExpansionError`, propagate without erasure. Foreign steps, disabled actions, self-loops, undefined/refused results and provider faults have distinct dispositions. Independent exact fixtures preserve the same occurrence order, draws and enabledness. | Interface inspection, owner-mismatch and cursor parity tests, and Rust compile controls |
| FR-1097-AC-10 | Each predicate route accepts an owner-validated observation with every relevant current row, pre-state, binding, history, clock, result and choice. One selected read preserves the four distinct readings, typed failure and original checked occurrence, receiver and available locus for settlement without reread. A changed owner, relevant binding, occurrence or phase prevents reuse. A step- or product-dependent reading is evaluated at its actual position even when the row repeats. A demanded temporal observation binds the receiver, including absence, once per position and instance for activation, capture and atom reads. Atom reads share one admission of their chosen capture vector. Source and strict package activation and capture reads agree on the authenticated observation, declaration-order values, undefined unused captures and typed stops. Scoped state-graph reads preserve exact values, available origins and typed constraint and terminal outcomes. A foreign observation invokes no callback, and a failed read initiates no second traversal. | Interface inspection, independent predicate parity and owner-mismatch tests, and Rust compile controls |
| FR-1097-AC-11 | Owner-bound ordered branching visitors represent single-row and multi-row specialist products, multiple or zero initial and successor positions, product-owned edge data, completed-parent decisions, and terminal classifications. Equal rows with unequal relevant product components stay distinct. A bounded protocol lasso is admitted only with the checker-issued `ZeroCountProtocolAdmission` inside its request-bound `CompleteLoopObservation` for the complete nonempty zero-count loop including closure; an ordinary bounded lasso remains refused. No TL production dependency points at FSL. | Rust compile controls and dependency inspection |
| FR-1097-AC-12 | Exhaustive simulation, seeded walks and statistical sampling use the shared stepping and admission contracts. In the A–B–A observation control, equal physical rows with unequal demanded observations produce independent transition facts. | Inspection and test |
| FR-1097-AC-13 | Equal-label, equal-target checked occurrences retain distinct choice ordinals. Identical untagged generic edges coalesce before seeded selection, preserving the distinct alternatives' ordinals. A singleton between two weighted choices leaves both recorded coordinates unchanged; a missing, shifted or excess draw gives the typed disagreement. | Test |
| FR-1097-AC-14 | A weighted statistical fixture retains the same ordered verdict, sample count and witness probabilities across worker widths. | Test |
| FR-1097-AC-15 | The exhaustive simulation cutover fixture records the route and storage mode and retains identical order, provenance, occurrences, findings, settlement and any reported bounded frontier or tree leaves across supported worker and spill modes. | Demonstration |
| FR-1097-AC-16 | Direct reachability retains ordered labelled edges and first parents at the exact state cap for one and multiple workers. A projected step view keeps both incoming edges to a shared terminal and refuses one below closure with the typed state limit. | Test |
| FR-1097-AC-17 | Global conformance over source and strict package keeps the same pending-at-Finish witness and replay under memory and spill. An insufficient spill allowance returns the storage cut with no witness. | Test |
| FR-1097-AC-18 | Two identical admitted roots exceed the least transition cap that admits the corresponding one-root realizability fixture. With sufficient budget, they double its play count, preserve the same role strategies, and reproduce the resulting closure on strategy replay. | Test |
| FR-1097-AC-19 | The migrated public protocol routes report actual shared stepping and store use and preserve semantic results across supported scheduling and retention modes. The displaced plumbing is removed at each caller cutover. | Demonstration and inspection |
| FR-1097-AC-20 | The history diagnostic cutover preserves recurrence classifications on the FR-226 concrete-label and queue-cycle controls, including a queue-local match whose observable labels differ. | Test |
| FR-1097-AC-21 | Refinement product identity retains the ordered concrete/abstract row tuple, history, mapping/alignment identity, canonically state-key-sorted hidden candidate keys, and enabled protocol configuration where applicable. With equal visible rows, changing only history, candidate keys, or mapping identity yields a distinct shared typed position; permuting the same candidate set preserves identity, and repeating the same complete tuple yields the same identity. | Shared `Position` identity control and Test (TC-547) |
| FR-1097-AC-22 | The worker control uses one caller thread at width 1 and distinct overlapping workers at widths 2 and 4. Deliberately reversed completion leaves the returned positions and their typed outcomes in input order. | Test |
| FR-1097-AC-23 | A ring's invisible successor is ample while its target is fresh. Publishing that target before the choice is used forces reconsideration and retains the visible alternative. | Test |
| FR-1097-AC-24 | A finite symmetric counter subject retains the same concrete, replayable witness and semantic transition stop across worker requests and memory/spill, under symmetry, partial-order reduction and their admitted combination. | Test |
| FR-1097-AC-25 | Public worker qualification records actual shared route use, real concurrency, the exact Commit counts and witnesses, wall and peak RSS, and completion or a typed stop with a delayed head, full staging and an oversized result. Reduced controls observe commit-time freshness and preserve concrete witnesses and fairness under reversed completion and forced spill. Inspection confirms that displaced worker and discovery plumbing is removed. | Demonstration and inspection |
| FR-1097-AC-26 | For each migrated admitted ordinary invariant request profile, including requests whose prepared and interpreted sites are mixed, interface and call-graph inspection finds one checked stepping implementation, one C2 exact publication implementation, and one ordinary BFS FIFO. The migration removes that profile's displaced route in the same change. An unmoved specialist caller and an independent reference implementation retain their existing algorithms and are not counted as duplicate routes for the migrated profile. | Test and Inspection |
| FR-1097-AC-27 | Under forced fingerprint collisions, equal complete typed targets return the same stable owner-scoped ID and unequal rows or product remainders remain distinct, including across growth, compaction, or spill. A successful duplicate hit preserves the first predecessor and appends each required edge occurrence, even at the state cap. If a hit-edge reservation fails or precommit cancellation fires, no new edge is appended, the first predecessor and prior graph remain unchanged, and temporary reservations are released. On a miss, inject failure or cancellation at each fallible reservation/staging point: no row, ID, predecessor, edge, or FIFO entry is exposed and all reservations are released. A later successful retry publishes exactly once. Submit synthetic and alias targets with a foreign or stale issuer, parent, or context and verify typed refusal before any ID, predecessor, edge, or FIFO change. | Test and Inspection |
| FR-1097-AC-28 | With a parent containing enabled, disabled, and enabled positions, suspend immediately before a disabled position and resume the same request-bound parent visit. The disabled occurrence is neither executed nor charged before resume; after resume it is observed once, subsequent findings and emissions are not repeated, and the original occurrence and canonical output orders match uninterrupted execution. A typed failure at the page boundary leaves the continuation failed and nonresumable, and releases its uncommitted page and reservations. Cancel one paused visit and drop a separate paused visit without resuming either; both continuations become nonresumable and release their uncommitted page, candidate, staging, and merge reservations. | Test |
| FR-1097-AC-29 | With a variable-key parent whose output exceeds the total staging budget, candidate spill denied, and only a bounded page budget available, commit pages in parent/page order without staging the whole parent. First inject a parent finding during the full parent-finding preflight and verify that it settles before any child C2 publication, with zero child IDs published. In separate runs, inject a later-page storage refusal and cancellation. Each run preserves only the already committed prefix, does not release that parent's children to the FIFO, leaves its edge range unreadable, and releases all uncommitted staging/reservations; no completed result is reported. Resume a paused run under the same request and parent visit and verify no repeated evaluation or charge. | Test and Inspection |
| FR-1097-AC-30 | Lend the admitted fields, receivers, arguments, result and frame choices in their checked order. Preserve optional absence and distinguish empty, incomplete, cancelled and foreign domains. An unrelated field without finite ranks does not prevent ranking an otherwise complete receiver or value domain. | Test and inspection |

## Dependencies

[FR-101](./FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md)
owns EN-1 order, settlement, and evidence. [FR-120](./FR-120-simulate-a-checked-package-s-state-family.md)
owns model identity and transition behavior. [FR-1070](./FR-1070-explore-finite-models-with-a-packed-native-cpu-transition-kernel.md)
owns the current finite native profile and exclusions; this requirement
does not widen them. [FR-1071](./FR-1071-preserve-en-1-safety-settlement-on-a-gpu.md)
owns the existing narrow safety qualification. The FSL facade remains the
authority for checked structural property views.
