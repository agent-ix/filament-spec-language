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
with these request members:

```rust
pub native_prepare_limits: NativePreparationLimits,
pub native_execution_limits: NativeExecutionLimitsV1,
```

The extensions are defined here; FR-126's base request remains unchanged.
These members are read only after the EN-1 router selects the native provider.
They do not affect reference-engine requests or protocol subjects. They are
operational request configuration and are excluded from FR-126's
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
- The request's `native_execution_limits` value, with independent resident
  bounds for candidate-tile rows and bytes, staged output slots and bytes,
  merge workspace bytes, and outstanding parent/task descriptors. The member
  is read only after the EN-1 router selects the native provider. It does not
  affect reference-engine requests or protocol subjects and is excluded from
  FR-126's `ModelCheckRequestIdentity`. Each field has its own typed capacity
  stop identity; none is derived from parent fanout or level width.
- The request cancellation handle for native-kernel preparation and finite
  execution, including cancellation while a candidate tile is being evaluated.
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

The resident execution-capacity contract is also owned by this requirement:

```rust
pub struct NativeExecutionLimitsV1 {
    pub candidate_tile_rows: u64,
    pub candidate_tile_bytes: u64,
    pub staged_output_slots: u64,
    pub staged_output_bytes: u64,
    pub merge_workspace_bytes: u64,
    pub parent_task_descriptors: u64,
}

pub enum NativeExecutionCapacityV1 {
    CandidateTileRows,
    CandidateTileBytes,
    StagedOutputSlots,
    StagedOutputBytes,
    MergeWorkspaceBytes,
    ParentTaskDescriptors,
}

pub enum NativeExecutionNeededV1 {
    Exact(u64),
    AtLeast(u64),
    Unrepresentable,
}

pub enum NativeExecutionFailureV1 {
    Capacity {
        capacity: NativeExecutionCapacityV1,
        bound: u64,
        needed: NativeExecutionNeededV1,
    },
    Cancelled(CancelCause),
}
```

Each member limits the maximum simultaneously resident resource named by its
field, independently of the other members. `candidate_tile_bytes` bounds the
sum across all simultaneously resident candidate tiles and includes every
immutable packed parent byte pinned by those tiles, candidate rows, variable
state keys, diagnostic payloads, and candidate event payloads. A parent pin
remains charged to `candidate_tile_bytes` while its continuation is suspended
between tiles, and is released only when that parent closes or its staged
expansion is discarded. `staged_output_bytes`
bounds the sum of staged successors, keys, findings, and diagnostic payloads.
`merge_workspace_bytes` bounds merge runs and all continuation ownership and
replay bookkeeping retained across tile boundaries. These bytes are charged
to exactly one owner while resident, including shared immutable parent backing;
they are not omitted or double-counted.
`parent_task_descriptors` separately bounds the count of outstanding parent
and task descriptors.

A zero or insufficient capacity returns an incomplete outcome only when the
search next requires the denied resource. After empty-parent and horizon checks
show that no candidate row, output, merge step, or parent/task descriptor is
needed, a zero bound alone produces no capacity stop. When the first actual use
does not fit, the engine returns the corresponding capacity identity, bound,
and needed value before retaining that resource. A capacity stop is not an
enumeration charge. The
FR-286 `StopRecord.setting` is the FR-255 name bound to the field:
`candidate_tile_rows` uses `model_check.native_execution_candidate_tile_rows`,
`candidate_tile_bytes` uses `model_check.native_execution_candidate_tile_bytes`,
`staged_output_slots` uses `model_check.native_execution_staged_output_slots`,
`staged_output_bytes` uses `model_check.native_execution_staged_output_bytes`,
`merge_workspace_bytes` uses `model_check.native_execution_merge_workspace_bytes`,
and `parent_task_descriptors` uses
`model_check.native_execution_parent_task_descriptors`. These six setting names and
their field bindings are introduced by this FR-1070 extension. Row, slot, and
descriptor capacity stops use FR-286's `search-limit` cause and `count` unit;
byte capacity stops use its `storage-limit` cause and `bytes` unit. `Exact`,
`AtLeast`, and `Unrepresentable` have the meanings defined above for native
preparation needs.

The limits do not cap the total logical candidate stream. When bounded output
space fills, the consumer may suspend the producer, consume or merge the
bounded output, and resume; suspension is not a capacity stop. An actual
capacity stop applies only when the minimum candidate tile, output slot, merge
step, or parent/task descriptor cannot fit within its corresponding limit. The
consumer SHALL use bounded replayable regeneration from immutable parent bytes
rather than requiring all-successor storage. Regeneration SHALL preserve
original logical charges and event identity while physical work is measured
separately.

## Permanent finite execution boundary

This section freezes the request and segment contract shared by the serial
reference runner and future resident CPU/PTX implementations. It does not
admit a new model shape or change FR-101 ordering, charges, diagnostics,
stops, or settlement.

`FinitePlanV1` SHALL bind one admitted package digest, subject identity,
ordered selected clause identities, semantic version, state-layout
version, source-map identity, and requested capability set. Preparation SHALL
reject a plan whose binding differs from the admitted request. A cached
prepared value SHALL revalidate all request limits and bindings before reuse;
it SHALL contain no request frontier, remaining budget, origin accumulator,
cancel state, or mutable settlement policy. Per-request scratch,
frontier, cancellation, and evidence state SHALL be isolated.

The compiler instance SHALL be bound to one immutable, admitted package and
subject selection when it is created. `prepare(plan, limits, cancel)` SHALL
compare every `FinitePlanV1` field against that compiler-owned admitted
binding; the plan cannot serve as its own trust root. A compiler may cache the
prepared code, but a cache key SHALL include the full binding and a cache hit
SHALL still validate the current limits and cancellation handle before reuse.

The shared API owned by `fsl-eval::execution` is:

```rust
trait FiniteCompiler {
    type Prepared: PreparedFinite;
    fn prepare(
        &self,
        plan: &FinitePlanV1,
        limits: NativePreparationLimits,
        cancel: &Cancel,
    ) -> Result<Self::Prepared, FinitePrepareError>;
}

trait PreparedFinite {
    fn expand(
        &self,
        parents: ParentRange,
        candidates: CandidateRange,
        scratch: &mut Scratch,
        events: &mut dyn EventSink,
    ) -> Result<ExpansionReceipt, FiniteExecutionError>;
}

trait ResidentRun {
    fn advance(&mut self, budget: SegmentBudget)
        -> Result<SegmentReceiptV1, FiniteExecutionError>;
}
```

The exact Rust visibility and concrete range storage are implementation
details; the method roles, ownership, and observable fields below are
normative. `ParentRange` identifies an ordered half-open range of already
admitted parent states. `CandidateRange` identifies an ordered half-open
range in each parent's candidate stream, before guard, clause, or relation
evaluation. `expand` SHALL continue inside one high-fanout parent when a
candidate range ends; it SHALL not treat a chunk boundary as a parent or
semantic boundary. `Scratch` is caller-owned and request-local. `EventSink`
receives only `StepEventV1` outcomes for candidates that have actually begun
evaluation, in reference order. It may request an admission stop at an event
boundary; it is not the transport for a host stop that occurs before a
candidate or while admitting edges.

Every `StepEventV1` SHALL carry a `CandidatePosV1` (parent ordinal and
operation, receiver, argument, membership, field, and result positions as
applicable), the checked source occurrence, exact per-counter charge deltas,
and exactly one tagged outcome: rejected with a typed diagnostic and no
post-state; a typed stop; a finding; or a packed post-state with its
transition descriptor, effects, and origin references. The `StepEventV1` wire
record is: version `u16`, outcome discriminant `u8`, parent ordinal `u64`,
candidate ordinal `u64`, then operation, receiver, argument, membership,
field, and result positions as six `u64` values (`u64::MAX` means not
applicable), checked source-occurrence index `u64`, charge-delta count `u16`,
then that many `(counter-name, delta)` pairs. A counter name is UTF-8 prefixed
by a little-endian `u32` byte length; pairs are sorted by counter-name bytes
and names are unique. All integer fields are little-endian; strings in
outcome payloads use the same length prefix. Rejected payloads contain
diagnostic code, cause, source-occurrence index, and a `u16` count followed by
field-name/value string pairs sorted by field-name bytes. Stopped payloads
contain setting name, cause, bound (`u64`), a needed discriminant (`Exact =
0`, `AtLeast = 1`, `Unrepresentable = 2`, `Unavailable = 3`), a `u64` amount
for discriminants 0 and 1, and a `u16` loss count followed by sorted
loss-name/amount pairs. The common checked source-occurrence index is the
stop's locus. Finding payloads contain
finding-kind string, output-state index (`u64`), and source-occurrence index
(`u64`). Post-state payloads contain output-slot index (`u64`),
transition-descriptor string, a `u32` effect count and effect strings in
semantic order, then a `u32` origin count and origin indices (`u64`) in
provenance order. The wire discriminants are fixed:
`Rejected = 0`, `Stopped = 1`, `Finding = 2`, and `PostState = 3`. Unknown
discriminants are malformed output. A rejected candidate still emits
its ordered charge/diagnostic event at the same point as the reference
relation. A segment split SHALL neither omit nor duplicate an event. EN-1's
`SearchPolicy` owns edge admission and settlement; kernel expansion SHALL not
commit edges or choose a verdict.

`CandidatePosV1` is the identity and order of one logical candidate evaluation
in the native relation. FR-1070 defines it for this contract; it is not an
edge ordinal. `EdgePosV1` is a pair of the parent ordinal and the zero-based
edge ordinal in that parent's distinct, fully prepared graph-edge run after
canonical ordering and coalescing. Its total order is FIFO parent
ordinal, unsigned-lexicographic transition-identity bytes, post-state key
bytes, then source-candidate occurrence in `CandidatePosV1` order. The
occurrence is the final tie-break only after parent, transition, and post-key
comparison; it does not replace any earlier key. The consumer SHALL retain
both positions where an event produces an admitted edge and SHALL never use
candidate order as a substitute for the preceding edge-order keys. When equal
transition identity/post-key pairs coalesce, the earliest candidate occurrence
in `CandidatePosV1` order supplies the retained origin provenance.

Host stops whose boundary is not a candidate outcome use a coordinator envelope,
not `StepEventV1`:

```rust
pub enum NativeCoordinatorBoundaryV1 {
    BeforeCandidate {
        parent_ordinal: Option<u64>,
        next_candidate: Option<CandidatePosV1>,
    },
    CandidateEvaluation {
        position: CandidatePosV1,
    },
    EdgeAdmission {
        parent_ordinal: u64,
        next_edge: Option<EdgePosV1>,
    },
}

pub struct NativeCoordinatorStopV1 {
    pub version: u16,
    pub boundary: NativeCoordinatorBoundaryV1,
    pub stop_record: StopRecord,
}
```

Version 1 is the only accepted envelope version. Its tagged boundary is the
canonical work position: `BeforeCandidate` represents cancellation before the
first candidate or before a later parent's next candidate; `CandidateEvaluation`
represents a stop at an evaluated candidate checkpoint; `EdgeAdmission`
represents a stop before the next edge, with `next_edge: None` at the end of
that parent's prepared edge run. The envelope carries the common FR-286
`StopRecord` unchanged, including every nullable member. It SHALL preserve
null setting, needed, or locus fields as null and SHALL NOT invent a
`CandidatePosV1`, `EdgePosV1`, setting, or source locus to fit the stop into a
candidate event. `EventSink` carries candidate `StepEventV1` outcomes only;
the coordinator path carries caller cancellation and consumer/admission stops
that a candidate event cannot represent losslessly. The native
`FiniteExecutionError` SHALL return `CoordinatorStop(NativeCoordinatorStopV1)`
for these host/coordinator stops.

The `native-coordinator-stop/1` wire form is UTF-8 JCS JSON with exactly the
top-level members `boundary`, `stop_record`, and `version`; `version` is the
JSON number `1`, not a string. `boundary` is a tagged object with exact phase
strings `before_candidate`,
`candidate_evaluation`, or `edge_admission`. Its exact members are `phase`,
`parent_ordinal`, and `next_candidate` for `before_candidate`; `phase` and
`position` for `candidate_evaluation`; and `phase`, `parent_ordinal`, and
`next_edge` for `edge_admission`. A candidate position is encoded as the
eight `StepEventV1` position fields
`parent_ordinal`, `candidate_ordinal`, `operation`, `receiver`, `argument`,
`membership`, `field`, and `result`, with `null` for each not-applicable
position. Every non-null ordinal or nested candidate/edge index in this
envelope SHALL use FSpec FR-331's `U64String`: a canonical decimal string in
the range `0` through `18446744073709551615`. This includes parent,
candidate, operation/receiver/argument/membership/field/result, and edge
ordinals. An edge position is encoded as `parent_ordinal` and `edge_ordinal`.
Optional ordinal/position members are present as JSON `null` when absent.
`stop_record` is encoded and read back by FR-286's common `StopRecord` codec
and schema, without projecting away nullable members. The strict reader
rejects an unknown or missing envelope member, an invalid phase payload, a
candidate/edge position whose parent disagrees with its boundary, an
unsupported version, a malformed FR-286 record, a JSON number in place of any
`U64String`, an out-of-range or noncanonical decimal string, or non-JCS input.
Re-encoding a successful strict read SHALL reproduce the original canonical
bytes exactly.

The runner SHALL keep each parent's output staged until its complete candidate
expansion is validated. A chunk ending inside a parent is continuation data,
not a committed prefix. The runner SHALL discard staged successors and
findings if that parent stops before completion, and SHALL settle the
incomplete result only when the parent reaches its canonical commit position.
It SHALL arbitrate findings, stops, and operational failures in canonical
parent/successor order; an earlier settled outcome takes precedence over a
later parent-local stop or failure. A state-invariant finding already settled
at the parent's canonical state position remains independent of that parent's
transition expansion.

`ResidentRun::advance` combines resident expansion and local buffering for
the requested segment without a host callback for each event. Its
`SegmentReceiptV1` SHALL include version, committed parent and candidate
ranges, event and post-state counts, ordered first stop/finding disposition,
stop setting/bound/needed/locus/losses where stopped, and checked high-water
marks for resident words and output slots. Its wire fields are emitted in this
order: version (`u16`), disposition (`u8`), parent start/end (`u64` each),
candidate start/end (`u64` each), event count (`u64`), post count (`u64`),
finding count (`u64`), first-stop event index (`u64`, or `u64::MAX` when
absent), first-finding event index (same sentinel rule), resident-word
high-water (`u64`), output-slot high-water (`u64`), transfer-complete (`u8`,
only 0 or 1). All multibyte integers are little-endian; native struct padding
is not part of the wire format. Version 1 is the only accepted version in
this contract. Dispositions are `Completed = 0`, `Stopped = 1`, `Found = 2`,
`Cancelled = 3`, and `Failed = 4`; unknown discriminants are malformed.
`Found` means a finding has settled at an earlier canonical parent position,
including one committed by a prior resident advance. A finding from an
incomplete parent's staged expansion is reported by its event index but does
not set `Found`. An earlier settled finding takes precedence over a later
parent-local stop. `Stopped` may carry both the index of a staged finding and
the stop index; the incomplete parent's staged finding is not settled. After
a stop, the resident run is terminal and every later advance returns a typed
terminal error without evaluating another candidate.

Each `WordSpanV1` descriptor contains version (`u16`), element width in bits
(`u8`, exactly 64 for version 1), alignment in bytes (`u8`, at least 8),
logical length (`u64`), and initialized length (`u64`); its payload is exactly
`logical length` little-endian `u64` words, aligned to the declared boundary.
Initialized length SHALL not exceed logical length.
Version 1 has no native pointer or implicit padding in its wire encoding. A
`CandidatePosV1` index is an unsigned zero-based `u64` into its corresponding
half-open range; a post-state index is an unsigned zero-based `u64` into the
initialized output-slot prefix.

A consumer SHALL validate version, discriminants, range containment, lengths,
indices, initialized extent, count relationships, counter relationships, and
transfer completion before reading any span or using any result. Receipt
event count SHALL equal committed candidate-range length; post and finding
counts SHALL not exceed event count; every present event index SHALL be below
event count and match the declared disposition. A malformed or incomplete
admitted receipt is a typed operational failure and SHALL NOT become a model
verdict, finding, or fallback retry.

The serial contract runner SHALL split at every candidate boundary, including
rejected candidates and high-fanout parents, concatenate `StepEventV1` values
in reference order, and reproduce the unsplit reference's ordered charges,
diagnostics, findings, and stop record exactly. A stop after admission SHALL
never retry on a different provider or cheaper limit contract. CPU and PTX
implementations use the same plan binding, event, word-span, and receipt
versions; a backend-specific capability remains outside the versioned
payload. The CPU and PTX routes SHALL remain independently gated until the
serial contract and exact route parity are demonstrated.

## Canonical arbitration, bounded parent preparation, and ordered commit

The consumer SHALL preserve FR-1070 `CandidatePosV1` order and FR-390's
full-parent preparation barrier while bounding resident work independently of
parent fanout and breadth-first level width. A candidate range is a tile of
one parent's logical candidate stream; ending a tile neither settles nor
restarts that parent. The request's execution limits SHALL independently bound
candidate-tile rows and bytes, staged output slots and bytes, merge workspace
bytes, and outstanding parent/task descriptors. Every bound is caller-visible
through a distinct request field and typed capacity stop. No configured resident
bound may be derived from total parent fanout, one parent's total candidate
count, or level width. An implementation SHALL make progress when it can
process the next required tile, merge step, output, or descriptor. The
scheduler SHALL reserve the resources required for the earliest unfinished
canonical parent/tile before later parents consume remaining capacity. This
reservation includes every resource that the next tile/merge/output/descriptor
actually needs, with its byte ownership, rather than assuming a tile alone is
sufficient. Later completed parents SHALL NOT occupy these reserved progress
resources or block that earliest tile. It SHALL stream empty
parents without retaining a descriptor for each one, and SHALL NOT require all
successor rows for a parent or level to be resident simultaneously.

Before admitting any edge from a parent, the consumer SHALL have validated the
complete logical expansion and established its exact FR-181 edge order. It
may keep only bounded tiles and output buffers resident, with staged output
regenerated from the same immutable packed parent and admitted plan. The
logical candidate stream, its charge deltas, and its `StepEventV1` identities
are recorded once. `PreparedFinite.expand` continuation SHALL resume at the
next unvisited `CandidatePosV1`. A bounded merge replay MAY privately
reevaluate an already visited position to reconstruct output, but it SHALL
preserve that position, suppress repeat logical charging, and reproduce the
same typed event. It SHALL NOT publish another event, finding, output slot, or
`Discovery` for work already staged or committed; a mismatch is an operational
failure, not a revised logical outcome. Telemetry and qualification evidence
SHALL report physical tile evaluations, repeated candidate evaluations, key
encodes, merge comparisons, and high-water marks separately from logical
charges and output counts, so regeneration and moved work are visible.

The canonical stop arbiter SHALL select the first denial in this work order:

1. After empty-parent and horizon checks establish which next resource is
   actually needed, observe cancellation at the existing FR-101 checkpoint.
   If the next work is empty and requires no bounded resource, no capacity
   stop is possible, even when a corresponding bound is zero.
2. Before candidate evaluation, preflight each fixed resource required to
   start that work. At one preflight point, check only required fixed-resource
   fields in this `NativeExecutionLimitsV1` order: `candidate_tile_rows`,
   `candidate_tile_bytes`, `staged_output_slots`, `staged_output_bytes`,
   `merge_workspace_bytes`, `parent_task_descriptors`. A field not needed at
   this point is not checked. In particular, do not preflight an output slot
   or output bytes for a candidate whose result has not shown that output is
   required. A fixed-resource denial uses the coordinator-stop envelope at
   that canonical boundary; it emits no candidate event or logical candidate
   charge.
3. Evaluate the logical candidate and publish its semantic candidate/charge
   events in existing EN-1 serial order. Existing logical charge denial or
   failure at its owner sub-event is selected at that point.
4. When evaluation produces a value whose retained size is value-dependent,
   compute its exact needed amount and charge/check the corresponding bound
   at the existing resource owner's point, after the value is known but before
   retaining it. This rule applies to variable candidate/key/diagnostic bytes,
   staged output bytes, and merge workspace bytes. For staged output, check
   the required output slot and then its value-dependent bytes in
   `NativeExecutionLimitsV1` field order. Select the first denial in this
   event sequence. A value-dependent denial emits one stopped event at the
   candidate position with only the logical charge deltas reached before that
   owner check; it emits no post-state/finding event, output slot, or
   discovery. The capacity denial adds no logical charge.

This sequence composes with FR-101-AC-18's same-logical-allowance and
canonical-head-denial precedence and FR-101-AC-19's cancellation checkpoint
parity: FR-101 still orders logical candidate charges and failures, while this
rule locates execution-capacity checks at their fixed preflight or original
value-dependent owner point. If a logical charge denial and a value-dependent
capacity denial coincide at one `CandidatePosV1` sub-event, the earlier
semantic charge event wins; a fixed-resource denial before evaluation wins
before any candidate event at that position. The cancellation poll precedes
the corresponding fixed-resource preflight. A selected stop is one
authoritative stop in canonical order: a representable candidate stop uses
its stopped `StepEventV1`; a host or admission stop uses
`NativeCoordinatorStopV1`. That publication transitions the consumer to
quiescing. In-flight work may finish privately, but SHALL NOT publish events,
charges, findings, edges, or discoveries after quiescing begins; no new
candidate evaluation may begin. Physical completion order SHALL NOT change
the selected cause or position.

Backpressure SHALL suspend a producer before it exceeds any tile, output,
merge, or descriptor bound. Suspension while bounded space is in use is not a
model-check stop: the consumer may drain or merge the bounded output and resume
the producer without changing candidate positions, logical charges, or
published records. After empty-parent and horizon checks establish that a
resource is required, a capacity stop applies only when its minimum tile,
output slot, merge step, or parent/task descriptor cannot fit under its
corresponding bound; it SHALL be reported before retaining that resource or
evaluating the next logical candidate. Cancellation or a consumer stop SHALL
select an authoritative stop and enter quiescing as specified above. After
that stop, no new candidate evaluation may begin, and in-flight work SHALL
publish nothing. A preparation stop before
the complete parent stream validates SHALL discard all staged successors and
parent-local findings, retain a state finding already settled at that parent's
canonical state position, leave that parent open, and publish no candidate
events or findings from later parents. This stop is not an admitted prefix. An
admission stop after complete preparation SHALL retain exactly the canonical
edge prefix admitted before the stop, reject the first unadmitted edge and
every later edge from that parent, leave the parent open, and publish no
later-parent edges. The first stop retains its original typed failure,
`CandidatePosV1`, charge position, and capacity identity; bounded regeneration
or tile boundaries SHALL NOT replace it with a new stop identity.

These execution limits bound resident memory and scheduling descriptors; they
do not cap the total logical candidate stream. A capacity stop is reported as
the corresponding typed incomplete outcome, never as a proof, refutation,
reference fallback, or permission to omit a suffix. The pass contract does
not require a particular worker count or scheduling strategy, so its bounds
and exact prefix remain applicable when the consumer later runs independent
parent work in parallel.

The packed restoration route SHALL preserve FR-101's typed state and key,
canonical bytes, state identity, transition order, and provenance/origin
references. Packing is optional: an unsupported or refused optional packing
workspace may retain native values only where FR-101 permits it, with the same
logical result and charges. The restoration and route matrix SHALL be
published before any route switch.

| Route | State representation and restoration | Settlement owner | Admission status |
|---|---|---|---|
| EN-1 reference | FR-101 native typed state and canonical key are authoritative; preserve state identity, transition order, and all source provenance/origin references. | Existing EN-1 `SearchPolicy`. | Active exact route. |
| Serial finite contract runner | Begins with the reference typed state; each packed post-state must decode to the same typed value and canonical key bytes, retain the same transition identity/order and provenance/origins, or fail operationally. | Existing EN-1 `SearchPolicy`; contract runner does not commit edges. | Contract qualification only; not a provider route. |
| Packed CPU | Decode each versioned word span to FR-101's typed state and key, then verify canonical key bytes, identity, transition order, and provenance/origins against the reference before the route can be admitted. | Existing EN-1 `SearchPolicy`; CPU expansion does not choose verdicts. | Not admitted by this contract change; requires exact serial parity evidence. |
| PTX resident | Validate transfer completion and every receipt/span bound before decoding to the same FR-101 typed state and key; verify canonical bytes, identity, transition order, and provenance/origins against the reference. | Existing EN-1 `SearchPolicy`; resident run reports a receipt and does not choose verdicts. | Not admitted by this contract change; requires exact serial parity evidence and separately qualified PTX evidence. |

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
| FR-1070-AC-9 | A finite plan is rejected when any package, subject, selected-clause, semantics, layout, source-map, or capability binding differs from the admitted request; a compatible cache hit revalidates current limits and owns no per-request mutable state. | Test |
| FR-1070-AC-10 | The serial contract runner splits at every candidate boundary, including rejected candidates and a candidate stream continued within one parent, then reproduces the unsplit ordered events, charges, diagnostics, findings, and stop record byte-for-byte under the canonical arbitration rule in this FR-1070 section and FR-101-AC-18/19. No parent commits until its complete expansion validates; earlier canonical logical outcomes retain their existing FR-101 precedence. | Test |
| FR-1070-AC-11 | A segment receipt and every referenced versioned word span are checked for version, range, length, initialized extent, index, discriminant, count, counter, and transfer consistency before use; malformed admitted output is an operational failure and cannot produce a verdict or retry. | Test |
| FR-1070-AC-12 | Resident advancement returns a versioned receipt with committed ranges, event/post counts, disposition, stop details, and high-water marks; split and unsplit resident runs preserve the same ordered reference result. | Test |
| FR-1070-AC-13 | Before a route switch, the published restoration matrix demonstrates FR-101 typed-state/key, canonical-byte, identity, order, and provenance restoration, and names the exact CPU/PTX/reference routes and their admission status. | Inspection |
| FR-1070-AC-14 | Vary one parent's fanout and empty-parent count independently, including a reversed diamond and cancellation inside every candidate tile. Candidate-tile rows/bytes, staged-output slots/bytes, merge workspace, and outstanding parent/task descriptors stay within their independent limits; the earliest unfinished canonical tile retains its progress resources even when later parents complete first. Split, regenerated, and unsplit runs preserve the full-parent barrier, FR-181 edge order, original logical charges, exact stop identity under the FR-101-AC-18/19 arbiter, first parents, frontier, findings, open/closed status, result/evidence/replay/certificate bytes, and publish no duplicate events, findings, output slots, or discoveries; preparation and admission stops follow their distinct discard/prefix rules. Physical reevaluation, key encoding, merge work, pinned parent/key/diagnostic/continuation bytes, and all resource high-water marks are measured separately. | Test |
| FR-1070-AC-15 | Force reversed physical completion while later parent output slots are full; the earliest unfinished canonical tile still progresses with every resource required by its next tile/merge/output/descriptor reserved, and the settled result equals the serial run. A zero bound with no demand after empty-parent/horizon checks produces no stop; the first actual use at that same bound produces a stop before retaining the resource. Keep parent/task pins byte-owned while continuation is suspended between tiles. Separately cancel at matched canonical logical checkpoints during preparation and admission and compare exact charge deltas, authoritative stop record, frontier, graph evidence, and prefix. At one fixed preflight, deny two or more required capacity fields and verify the first field in `NativeExecutionLimitsV1` order wins; request cancellation at the same checkpoint and verify it wins before preflight. Use paired cases at the same `CandidatePosV1` sub-event: a fixed-resource denial uses the coordinator envelope before evaluation and wins before a logical charge event, while a value-dependent output-byte denial follows the existing semantic charge event and loses to a logical charge denial at that point. Run same-budget parity separately from subminimum-capacity cases; only the latter may produce a capacity stop. The stop owner transitions to quiescing; private in-flight work cannot publish effects, and no new evaluation starts after quiescing begins. | Test |
| FR-1070-AC-16 | Cancel before the first candidate and separately during edge admission. The first stop carries a `BeforeCandidate` boundary and the second an `EdgeAdmission` boundary in `NativeCoordinatorStopV1`; each retains its exact canonical boundary and unchanged FR-286 `StopRecord`, including null setting, needed, or locus fields where the common record has them null. Encode both as `native-coordinator-stop/1`, strictly read them back, and require byte-identical re-encoding. The string ordinals `"9007199254740992"` and `"18446744073709551615"` round-trip in every applicable parent, candidate, and edge index. Strict reading rejects JSON numbers for these fields (including `9007199254740992`), `"01"`, `"-1"`, `"18446744073709551616"`, a string version, version other than numeric `1`, non-JCS member order/whitespace, and a nested position whose parent disagrees with the boundary; it preserves absent members as `null`. Neither stop is fabricated as a `StepEventV1`, the `EventSink` receives no event after quiescing begins, and in-flight work publishes no later event, charge, finding, edge, or discovery. | Test |

## Dependencies

- **Upstream**: [FR-101](./FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md), [FR-120](./FR-120-simulate-a-checked-package-s-state-family.md), [FR-126](./FR-126-check-a-finite-model.md), [FR-255](./FR-255-name-the-setting-that-raises-a-reached-limit.md), [ADR-018](../decisions/ADR-018-temporal-properties-over-every-behaviour.md).
- **Downstream**: [NFR-147](../non-functional/NFR-147-measure-the-packed-native-model-explorer.md).
