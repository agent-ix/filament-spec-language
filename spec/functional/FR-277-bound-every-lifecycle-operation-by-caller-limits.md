---
id: FR-277
title: "Bound every lifecycle operation by caller-configurable limits"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-275
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-096
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-260
    type: references
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: references
  - target: "ix://agent-ix/filament-specification/FR-300"
    type: depends_on
---
# FR-277: Bound every lifecycle operation by caller-configurable limits

## Description

Every bound an FSL lifecycle operation (FR-275) enforces SHALL be a field of
the limits value the caller passes, with a published default the caller can
replace (ADR-029 LC-4). A reached value, storage, live-frame or search limit
returns the operation's specified limit or stopped outcome with its setting,
bound and needed size or count; it is never read as success. A workspace
reservation failure is distinct from a semantic value-limit refusal. The
formatter's output budget follows FR-003's `resource_exhausted` outcome and
FR-255's `format.output_bytes` row.

Evaluation has no work fuel or shared charge budget. Recursion is bounded by
live-frame admission, and elapsed effort by the finite monotonic deadline
inherited from intake through publication. The finite default deadline applies
unless the trusted-local path explicitly supplies `DeadlineSupply::Unbounded`;
external replay, independent checking, servers and third-party packages
always use a finite deadline. Every fixpoint has a progress argument or an
iteration cap. The step counter is diagnostic only under S1 below, never a
semantic limit or verdict.

## Inputs

The operation's limits value. Each field has a published default, available
as the limits type's `Default` value, except a field whose type has no
`Default`: `ValueSizeLimits` (the eight independently named settings
`integer_bits`, `decimal_digits`, `scale_expansion`, `text_input_bytes`,
`text_scalars`, `normalized_scalars`, `unit_edges` and `value_occurrences`),
`V2ReadLimits.storage`, `EmitLimits.output_bytes` (FR-255) and
`AnalyzeLimits.deadline` (FR-281's `DeadlineSupply`). A limits type holding
such a field has no `Default`; the operation's resolver supplies the finite
published default when the caller omits the deadline, while a trusted-local
caller may explicitly provide `DeadlineSupply::Unbounded`. Its other fields
keep their `Default`.

## Outputs

On reaching a bound, the operation returns its specified typed limit or stop
record; FR-003 retains the typed `resource_exhausted` outcome for format.
`LimitExceeded` and stop records carry the setting, bound and needed size or
count, with the `Locus` where the producer knows one (FR-096). A deadline or
cancellation yields a stopped/incomplete outcome, never a verdict. A checker
stopped before completion establishes nothing.

## Behavior

- Each lifecycle operation shall read every bound it enforces from the
  limits value its caller passes.
- The format operation shall read `output_bytes` from `FormatLimits`; the
  settings operation shall route `format.output_bytes=<n>` to that field.
- Each limits type shall give every field a published default that the
  caller replaces field by field.
- Each lifecycle operation that reaches a value, storage, live-frame or
  search bound shall return its typed limit or stop record with setting, bound
  and needed size or count.
- The format operation that reaches its output-byte bound shall return FR-003's
  `resource_exhausted`/`input-bytes-exceeded` diagnostic naming
  `format.output_bytes`, configured bound and emitted UTF-8 byte count, with no
  partial output.
- A reached limit shall never produce a success outcome.
- Each lifecycle operation shall admit nested evaluation through explicit
  live frames and shall not rely on native stack depth as a resource limit.

### Diagnostic step counter (S1)

One `u64` counter is shared by an execution across nested evaluator loops,
calls and resumes. It starts at 1 and increments once immediately before
each evaluator task or node is dispatched. It may be shown in progress output and
as build-specific diagnostic data, and may support an optional
`--stop-at-step N` control. That control injects a stop before task N's
effects; a stop observed inside a kernel operation replays from that
operation's entry. The counter is diagnostic only: it is not a limit,
contract, verdict input or parity requirement, and no other behavior may
depend on its value. A common `StopRecord` may carry its value in the optional
build-specific `steps` field; `steps` is excluded from standard portable
fields and every contract comparison, including certificates, identity and
parity. The same-build stop-at-N behavior is a diagnostic capability, not a
CI assertion; CI tests that need a stable stop use named bounds, fake clocks
or injected cancellation instead.

The optional `--stop-at-step N` control is available only on a single-threaded
route or one whose dispatch order is deterministic by construction. Under the
same build, input, effective bounds and route, repeating N SHALL inject the
stop before dispatch N's effects, reproduce the same completed prefix and
return the same-build diagnostic `steps` value. A stop observed inside a
kernel operation replays from that operation's entry. Parallel routes SHALL
make no stable task-number or stop-at-N reproducibility assertion. Exact step values and stop-at-N prefixes
are same-build diagnostic evidence only: they SHALL NOT be protocol assertions
across builds or enter certificates, identity, parity or portable result
comparisons (QSL-4936 §7 R6; QSL-4937 design ruling).

## Supplied-value phase contract

### Supplied-value phases

The following phase contract SHALL govern both public checked-call admission
and replay argument processing. It preserves FR-098's semantic conversion
counts; helper traversal events SHALL NOT redefine converted nodes.

| Phase or counter | Unit and owner | Caller-visible bound | Aggregation |
| --- | --- | --- | --- |
| Admission helper events | Runtime-value visits and iterative type-comparison events under FSV FR-109 | `supplied.admission_work_units` | A discrete count owned by supplied-value admission across the request |
| Conversion helper events | Witness preflight, descriptor inspection, type resolution and materialization events | `supplied.conversion_work_units` | A discrete count owned by conversion across the request |
| Converted semantic nodes | FR-098 nodes converted | `supplied.converted_nodes` | Count each converted node once |
| Semantic value size | One supplied value's occurrence count and payload size | FR-255 value-size settings | Bound one semantic value; independent of traversal counts |
| Evaluation | Evaluator tasks dispatched | FR-277 evaluator step counter | Diagnostic only under S1; never a bound or outcome cause |

- FSL SHALL expose a typed supplied-value limits value with independent
  `admission_events` (A) and `conversion_events` (H) fields, and the
  magnitude bound `numeric_magnitude_bits` (B), on its public
  checked-call and replay limits where the phase applies. Their setting
  names are `supplied.admission_work_units`,
  `supplied.conversion_work_units` and `supplied.numeric_magnitude_bits`,
  distinct from population admission's discrete visit count. They are not
  FR-255 setting-table rows: this requirement owns them, each a caller
  limits field with a published default (A and H 16777216 units, B 4096
  bits; FR-255 Behavior 1 names only their carrying type). The units of A and
  H are the supplied-membership and
  conversion-helper events below, independently of whatever evaluation limit
  the caller chooses. A default is never computed from a caller's evaluation
  allowance, an existing expression/declaration-work default or a runtime
  measured count, and no one of the three is ever unbounded. At its default each
  ceiling SHALL permit the unchanged full TC-830/831/906 Tree to complete.
  A replay request carries these three fields in the typed `limits.supplied`
  member of the shared replay request (FSpec FR-323), not in `stage_limits`:
  that closed member carries only recompile stage settings under FSpec
  FR-460/461. FSL SHALL NOT add a private member to the shared request. It
  SHALL NOT derive any of them from another stage's count bound, multiply a
  bound, reset helper counts between arguments, or bypass a phase.
- `supplied.numeric_magnitude_bits` (B) is the caller-owned finite magnitude
  bound for Integer and Rational supplied-value admission, the finite operand
  bound that FR-277-AC-6 requires. Its envelope semantics are FSpec FR-323's
  and its kernel operation is filament-exact FR-380's; FSL SHALL apply them
  unchanged. An omitted B in the caller API resolves to the published default
  4096, so an omitted and a stated 4096 are the same request; a different
  stated B is a different request. A malformed, above-u64, null or
  `stage_limits` B is a typed input refusal before admission. A bit length
  above B stops before retaining or evaluating the value, with cause
  `value-limit`, setting `supplied.numeric_magnitude_bits`, bound B
  and exact needed bit length; zero has bit length one. The value-in-domain
  operands (3 for Integer, 6 for Rational) are covered; covering type-link
  operands is a norm that no implementation is yet qualified to meet.
- Every helper event SHALL have exactly one initiating-phase budget owner.
  FSL conversion invoking FSV membership SHALL pass its conversion budget;
  direct or final checked-call admission SHALL pass its admission budget.
  A physical operation is counted once in that initiating phase, not both.
  Descriptor inspection, runtime type resolution and materialization
  initiated by conversion SHALL use the conversion budget.
  A bounded reusable FSV helper for these tasks SHALL receive that explicit
  owner bound; it SHALL NOT also count the same event in admission.
- Admission SHALL preserve the reviewed released FSV trust boundary for
  already admitted nested Option/Composite/Collection values. A runtime
  occurrence visit is counted only when that membership contract actually
  inspects the occurrence; semantic `occ` counting remains a separate
  complete occurrence count. No universal descendant revalidation is
  introduced by a visit bound. FR-321's explicit union payload admission
  rules still require their reviewed union baseline.
- Each event SHALL be checked before its work. A denied event SHALL remain
  unspent. Limits of zero SHALL be enforced as zero, and checked counter
  overflow SHALL deny the event without wrapping or performing its work.
- FSL SHALL pass the original caller Cancel to every phase and helper,
  including later arguments. It SHALL NOT replace it with a fresh token,
  reinterpret cancellation as limit exhaustion, or reset cumulative phase
  counts.
- Public pre-call failure SHALL retain its typed FSL phase, identifying
  `admission` or `conversion` and the parameter position where known, with
  distinct outcomes for invalid input, limit, cancellation, measured storage
  failure and capacity failure. A limit SHALL carry the common stop record
  with cause, setting, bound, needed amount/count and available location and
  route position. Count overflow makes `needed` unrepresentable. Cancellation
  SHALL retain its original cause. Storage/capacity
  SHALL retain the failed operation and its available measured quantities;
  unavailable measurements SHALL NOT be invented. Reservation SHALL be
  fallible and precede mutation; no partial admitted value is success.
- This outcome SHALL NOT be a declaration `EnvironmentFailure` or `Stop`,
  or an evaluator step; it remains a typed pre-call phase outcome.
  Invalid kind/domain input SHALL retain `WrongValueKind` and its existing
  refusal boundary. Replay SHALL project a pre-call limit as
  `inconclusive`/`NoValue` with the common stop record identifying the
  supplied-value phase; other failures SHALL retain their distinct typed
  phase cause. A pre-call failure SHALL identify that no call was evaluated
  and produce no semantic value outcome.
- FSL's union-specific membership integration SHALL require a reviewed FSV
  declaration/member/type-comparison contract supporting unions. Released
bool-only `TypeEnvironment::admits` and private declaration counts that
duplicate evaluator fuel SHALL NOT substitute for that public contract. No union descriptor or
  private API signature is prescribed here.

### Supplied-value count ownership

Checked-value admission counts only the discrete membership events its
contract actually inspects. Conversion counts only conversion-owned visits.
Snapshot and invocation document bytes, objects and values remain FR-106
admission limits, and model normalization remains FR-056's own node, edge
and candidate counts. None of these limits is derived from evaluator steps or
kernel charges, and no retired work-accounting identity is reinterpreted as a
membership event.

The present settlement governs supplied-value admission to the S6a Value
checked-call seam and replay witness conversion (FR-090/098/321/322). It
does not exempt a composed/native API from its applicable validation rules.
If an operation invokes one of those APIs, that API SHALL still perform
its prescribed charges against its own caller-configured limits; those
counters SHALL NOT be merged into S6a evaluation or conversion-node units.
FSV's trusted admitted nested-value boundary governs membership only; it
SHALL NOT suppress a node/entry inspection that NFR-009 requires
at their own public boundaries.

The supplied helper limits are caller-owned supplied-value bounds
(ADR-014 B-2), not compiler/reader stage limits. Each is a named value-size
field, never a shared evaluator meter or work counter. The common stop's route
position identifies the supplied phase and the location identifies the
denied helper event. Supplied A/H SHALL NOT be stored in replay `stage_limits` or
reclassified as B-3 (ADR-014 section 1). Per-argument value-size limits use
the same independently named B-2 fields.

### Acceptance counts

Exact and one-less acceptance (A-1 denies, A admits; H-1 denies, H
permits) uses the actual event sequences A and H that the implementation
executes under the event tables of this requirement and FR-098, never a
count predicted from source. The unchanged full fixture's default success
is required independently of those counts: a default that does not admit
the fixture fails the contract and is corrected explicitly in FR-255, never
by a multiplier, reset or bypass. FR-255 names the caller settings for these
independent owner counts as `supplied.admission_work_units` and
`supplied.conversion_work_units`; the separate value-size bound is
`supplied.numeric_magnitude_bits`. None derives from an evaluator task or
charge boundary.

### Projection into existing FSL carriers

This is an explicit amendment to the FSL pre-call carrier contract, not a
new evaluator cause. FR-090's `CallFailure` seam SHALL retain its existing
`Input`, `Fault` and FR-276 `Cancelled` arms and gain a typed supplied-phase
failure arm for helper limits and storage/capacity failures. Invalid input
SHALL remain `Input(InputRefusal)` with the original kind/parameter or
reference refusal; cancellation SHALL remain `Cancelled(CancelCause)`
(`Requested` or `Deadline`), category incomplete, never a limit. A helper
limit is carried as the shared `StopRecord` through the existing typed limit
outcome; successful helper counts are not public fields.

Every helper or evaluation bound SHALL use FR-286's common stop record with
cause, setting, bound, needed amount/count, location, call stack, route
position and optional build-specific diagnostic steps. The record has no
usage or per-event accounting fields.
Attempted-count arithmetic SHALL be checked; overflow is reported as
unrepresentable `needed`, never wrapped. The route position and location
identify the operation phase and denied helper/node/occurrence.

FR-098's existing no-call settlement SHALL retain FR-072's arm, category
incomplete, `inconclusive`, `NoValue` and absent value/witness, carrying the
common stop record for the supplied-value bound. Wrong-kind input SHALL remain the existing typed replay
admission refusal, not a settled evaluator refusal. Cancellation SHALL
return the existing cancelled operation failure with its original cause
and no partial replay result (FR-276). Measured storage and capacity
failures SHALL carry their original shared typed cause in the supplied-phase
failure arm, not a limit or an InternalFault.

FR-096's `RefusalRecord` code/category/locus/catalog-field rule and FR-072's
shared result-envelope authority SHALL remain in force. A bound stop is not a
refusal record. FSL SHALL use the shared stop wire and SHALL NOT privately
extend FSpec's envelope or replace a bound stop with an input or internal
error.

### Logical events and bounded subordinate work

Helper traversal is counted as logical events plus independently bounded
helper inputs. Each following actual logical step SHALL cost one unit in the owning
helper budget; it is not a measurement of internal limb/key comparisons.
This table assigns FSL integration ownership; FSV's supplied-membership
event ordering, trusted-value boundary and union baseline remain its
reviewed FR-109 contract. It SHALL NOT prescribe a nonexistent union API.

| Actual step | Owner and count boundary | Cache/delegation rule |
| --- | --- | --- |
| Logical value visit | Initiating phase: one per runtime occurrence actually inspected by FSV supplied membership | Existing trusted nested-value boundary and invalid-stop order; unvisited descendants cost no visit |
| Logical type comparison | Initiating phase: exactly one per compared PAIR OF type-chain LINKS under FSV FR-109, including the initial expected/actual pair | No extra expected-type-entry charge; neither an individual link nor an entire chain replaces this unit; cache preserves logical count and first denied event |
| Logical child schedule | Initiating phase: one per actual child scheduling operation prescribed by FSV FR-109 | Count before fallible worklist reservation/mutation; do not also hide it inside a value visit |
| Logical descriptor query | Initiating phase: one per descriptor query prescribed by FSV FR-109 | Cache hits preserve logical query count; FSL/FSV delegation does not count the same query twice |

Unhooked numeric/enum/registry subordinate work is a helper-cost premise,
not a fifth logical event or helper-entry debit. Its cost is included in
the initiating check/query and requires independently bounded helper
inputs plus source proof of finite work, temporary storage and cancellation
behavior. No invented per-limb/key-comparison charge is permitted.

These are descriptive event labels, not invented public enum/API spellings.
FSL SHALL use FSV FR-109's actual published event definitions and ordering.
FSL's separate witness preflight/materialization work remains FR-098-owned;
its delegated FSV events use that same conversion phase budget. A later
final-admission invocation is new actual work owned by admission, not a
transfer of conversion spend or a reset within either phase.

One performed logical comparison or lookup SHALL appear once, in its
explicit owner budget. A facade/helper delegation that reaches the same
lookup is one event, not a facade event plus a helper event. Repeating an actual operation
counts a new event; returning an already computed result cannot trigger a
fabricated second visit. Successful helper spend SHALL not reset on a
cache hit, helper return or argument boundary. For identical input, admitted
environment and incoming budget (including nonzero already-spent work),
cold and warm caches SHALL preserve both the logical event count and the
complete first-denial record. Original Cancel SHALL be
polled before each scheduled logical step and after an invoked helper
returns, before any subsequent mutation or event. This promises no callback
inside an unhooked helper and no wall-clock cancellation latency. The public ceiling SHALL remain a caller
choice, never a derived multiplier of those sizes or the evaluation bound.

An actual failed worklist reservation SHALL preserve its measured request
and native byte/additional-element unit. Checked representation-size
overflow SHALL remain distinct from counter overflow and allocator denial.
After removal of a storage denial, retry with the same input/environment
and initial budget SHALL follow the same membership rules and yield the
same result as a fresh attempt, with no retained partial admission.

### Selected independently bounded helper-input contract

Released kernel Boolean
numeric membership and FSV declaration-map/ancestor search expose no
per-limb/per-comparison WorkBudget or original-Cancel hooks. Their logical
event limits bound invocation counts only. The separate helper-input contract
must establish a finite bound on each invocation's internal work before the
logical schedule can claim bounded traversal. FSL SHALL NOT copy their algorithms or extend private
declaration budgets to manufacture those hooks.

| Helper input | Required independent bound and source proof | Owner boundary |
| --- | --- | --- |
| Numeric membership | Finite stored numeric size for every value and domain endpoint, and finite scale/exponent inputs; prove the released operation terminates with work bounded by those sizes | FSV identifies the actual kernel operation and public/admitted size access; kernel owns semantics, FSL supplies the invoking phase context |
| Decimal membership temporary storage and cancellation | Establish a separate temporary-storage bound, actual fallible reservation/failure path and original-Cancel observation boundary; numeric input sizes alone do not establish these guarantees | IR-718 SPEC and IR-719 implementation own the enabling capability; reviewed typed integration is a qualification prerequisite, not a new FSL runtime error |
| Enum / registry / ancestor search | Finite admitted member/declaration/ancestor entry counts and key-content sizes; connect actual immutable environment sizes to its effective caller-configured admission/byte limits | FSV registry and membership contract, after IR-713; no guessed descriptor/signature |
| Type resolution / structural comparison | Finite reachable type-node/link counts and bounded scalar/key content, with source-proven cycle/termination behavior; no type nesting-depth ceiling | FSV's existing admitted-type boundary; FSL conversion owns its actual descriptor/materialization invocations |
| Witness helper inputs | Finite replay encoded bytes and complete semantic occurrence/node counts; subordinate numeric/type/registry helpers additionally satisfy the rows above | FSL FR-098/263 and FSV's helper-input contract; occurrence/node limits alone do not bound an arbitrarily large numeric leaf |

These bounds must identify the actual existing published limits fields or
an explicitly owned helper-input amendment, their effective finite values,
and a bounded way to establish the input sizes before the unhooked operation.
A claim that inputs are merely admitted is not that proof. Replay's byte
limit alone is not proof about a direct caller's kernel values. Missing
size access/bounds or an unproved terminating type chain remains an explicit
source gate; no implicit unbounded input or free cached work is allowed.

Released decimal membership's `compare_shifted` performs BigInt decimal-digit
formatting and shifted multiplication (`abs * 10^shift`) with no helper
budget, original-Cancel hook or demonstrated fallible temporary reservation.
The input-size reasoning above does not prove bounded temporary storage or
the required cancellation/storage-failure behavior for that operation.
FSV FR-109's Integer interval premise is at most TWO INTEGER COMPARISONS;
its Rational membership premise is at most FOUR INTEGER COMPARISONS,
without cross multiplication. Each comparison uses sign/length and at most
the larger operand's limb count, bounded conservatively by admitted
magnitude-bit bound B. The bound SHALL cover every operand: the supplied
Integer and both interval endpoints, or the Rational numerator/denominator
and all interval endpoints. These are not two/four limb comparisons.
Qualification SHALL identify the authoritative helper operation and actual
finite operand bounds; these cost premises neither qualify Decimal storage
nor select any numeric/type bound: the cost premises pick none, and the
published default of B is the caller-limits default above.

Before a supplied-family path is qualified, every required helper SHALL
satisfy the source-proof prerequisites above and its actual typed consumer
mapping SHALL be reviewed. Missing proof or mapping is an implementation
qualification BLOCKER, not a runtime invalid/limit/storage/unsupported
result or an unavailable-mapping error code. In particular, Decimal
qualification remains blocked until IR-718's reviewed capability is
implemented through IR-719 and the typed FSV/FSL mapping is approved.
No successful bounded-admission claim, default bypass or invocation of an
unqualified substitute discharges this prerequisite. Actual observed
storage/capacity failure or cancellation SHALL retain its original typed
cause, with no partial admitted value or evaluated call result.
Once the owning reviewed capability is enabled, Decimal positive replay
and its original invalid-domain controls remain mandatory under FR-098
AC-10 and TC-906; Decimal is not removed or made an optional feature.

FSV must establish a finite work function for each bounded helper input.
Then a finite number of admitted logical invocations, each on independently
bounded inputs, bounds total helper work without pretending to count its
internal comparisons. This reasoning is not an established released-source proof and is not a
request for a new kernel API. If FSV's source
proof cannot establish it, main SHALL route the precise bounded-helper API
gap to the existing owning IR plan (Decimal: IR-718/IR-719) and preserve the QSL-503 blocking edge. It SHALL NOT
implement a copied helper or silently change event units.

## Reference carrier resource scope

The package-bound reference carrier operations for native source transitions,
task-transition templates, task-product certificates and task-product zone
certificates SHALL use the original caller's work/storage budget and Cancel
throughout scalar processing, nested transitions and nested carrier members.
This includes wire construction and restoration of scalar text, integer and
rational members, state keys, DBM cells and closure, source clock names,
containers, bounds and witness paths. An operation SHALL admit its work before
performing it, and SHALL admit the full requested storage capacity before a
fallible allocation or mutation that requires that capacity. Checked size
arithmetic SHALL precede allocation. Delegation SHALL not reset the budget,
charge a delegated operation twice or refund successful work/storage when a
later operation fails. Cancellation SHALL be polled at the owning operation's
admission points and after an invoked helper returns, before the next mutation.

Every independently returned reference carrier wire value SHALL fit the
canonical UTF-8 byte ceiling supplied to its `ReferenceScope`. The scope's
current caller contract is the explicit `filament_canonical::Limits` argument and
the existing `identity.input_bytes` setting/error mapping (FR-259); this
amendment adds no setting, default or implementation ceiling. One complete
outer carrier SHALL be encoded by the existing canonical writer before its
wire value is returned. Its measured bytes SHALL include object/array syntax,
member names, escaped text, scalar metadata, supplied identity and every nested
transition, template and task-product member. A nested builder SHALL share the
outer root's byte check; it SHALL not finalize or debit an independent output
root. Scratch encodings remain actual work/storage but SHALL not count as
additional emitted carrier roots. Independent top-level calls on a reused
scope SHALL each apply the caller's given byte ceiling, while retaining the
scope's cumulative work/storage spend.

A denied work/storage operation, original cancellation cause, failed
reservation, size overflow or canonical byte refusal SHALL preserve the
existing typed reference/resource cause and the member's full nested pointer.
A complete-root byte refusal SHALL retain the existing configured bound,
attempted canonical byte count and `identity.input_bytes` setting. A failed
conversion SHALL return no partial carrier or restored certificate. With
sufficient resources, canonical bytes, native round trips and existing
malformed-member refusal order/pointers SHALL remain unchanged.

The nominated Exact dependency does not yet expose caller-reserved
construction of a non-integer `Rational` (provider tracking QSL-3916).
For this dependency cohort, reference-aware bounded restoration SHALL use the
owner's caller-reserved integer parsing and canonicality checks before deciding
whether rational construction is needed. A rational whose canonical denominator
is one SHALL remain supported through the owner's allocation-free
`Rational::from_integer` constructor, including a multi-limb numerator. A
well-shaped, canonical rational with a positive denominator greater than one
SHALL stop at its rational member with a distinct typed rational-construction
helper-unavailable cause carrying QSL-3916 and the complete nested pointer.
This cause SHALL remain within the existing reference/resource arm of the
carrier error. Malformed members, a zero or negative denominator, and an
unreduced rational SHALL retain their existing shape/canonicality refusals.
The unavailable helper SHALL NOT be called through an unreserved constructor,
an unlimited reservation or a copied reduction algorithm. This narrow
restoration refusal SHALL NOT disable scalar integer processing, integer-valued
rationals, other supported certificate members or encoding of any rational.
The original caller work/storage budget and Cancel SHALL govern the preceding
validation, and denial or cancellation of that next validation operation SHALL
retain its original typed cause rather than becoming helper-unavailable.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-277-AC-1 | For each field of the limits types of all twelve operations (`parse`, `format`, `select`, `check`, `check_fences`, `package`, `execute`, `analyze`, `monitor`, `replay`, `inspect` and `render`), running the operation over its TC-755 step 6 input with that field one below the needed size/count returns FR-286's common stop record naming cause, setting, bound and needed amount; `intake.input_bytes` uses `input-limit`. The formatter retains FR-003's typed size diagnostic for `format.output_bytes`. `execute` returns `Incomplete` with the record; `analyze` settles each open item `incomplete` with that stop as its cause. At the exact needed bound, the operation succeeds. The supplied-value limits type is covered by AC-4 and AC-5. | Test (TC-758, TC-931) |
| FR-277-AC-2 | On a thread with the platform's default stack, a source whose body is a 100,000-term sum checks successfully when the caller raises `s3.nodes` to fit it, and with `s3.nodes` one below its node count refuses with `LimitExceeded` naming `s3.nodes`; no outcome names a depth. | Test (TC-758) |
| FR-277-AC-3 | `execute` stops at its configured value, storage, live-frame or search bound with the shared stop record carrying cause, setting, bound, needed size or count, location, call stack and route position. The result carries no evaluator usage total. | Test (TC-758) |
| FR-277-AC-4 | TC-830 and TC-906 distinguish admission/conversion limits, invalid input, caller cancellation, measured storage failure and capacity failure through the typed phase outcome above. A limit uses the common stop record with setting, bound and needed event count; it performs no denied step. A pre-call stop has no call result. Zero ceilings and checked overflow cannot admit a value. | Test (TC-830, TC-906) |
| FR-277-AC-5 | Across multiple arguments and nested helpers, TC-906 retains the same original Cancel and cumulative admission/conversion budgets. No helper event is debited twice or seeded into converted-node counts; cancellation at a later argument remains cancellation, and a failed reservation precedes mutation with no partial success. | Test (TC-830, TC-906) |
| FR-277-AC-6 | For each claimed supported supplied-family path, qualification identifies every required indivisible helper and its authoritative operation, actual finite bounds for all operands/inputs, finite work and peak temporary-storage proof, original-Cancel response boundary, actual fallible failure route where storage is required and reviewed typed consumer mapping. Omitting any premise blocks implementation qualification, not a fabricated runtime result. Decimal's tiny [0,100], 1@0, scale-2 allocation falsifier remains blocked until reviewed IR-718/implemented IR-719 capability and typed integration satisfy these premises; once enabled, FR-098 AC-10's positive Decimal replay remains mandatory. TC-906 steps 8-9 inspect this prerequisite and its missing-premise negative control. | Analysis (TC-906) |
| FR-277-AC-7 | Supplied-value admission enforces the finite `supplied.numeric_magnitude_bits` value bound; a value that fits the bound is admitted and one that exceeds it stops with exact needed bits and operand location. Helper traversal uses discrete admission and conversion event counts owned by their respective phases, independent of evaluation. | Test (TC-906) |
| FR-277-AC-8 | On the 1,000-nested-`not` TC-3242 source, `check`/lower succeeds with `s3.nodes` at the entered node count; one below returns `LimitExceeded` with kind node count, bound one below the count, that count as the refused count, and setting `s3.nodes`. No outcome names a depth (FR-277-AC-1/2). | Test (TC-3242) |
| FR-277-AC-9 | On TC-3242's left-associated sum of exactly 10,000 integer terms, `check`/lower succeeds when the caller raises `s3.nodes` to the entered-node count; one below returns `LimitExceeded` naming `s3.nodes`, with the configured bound and refused count. | Test (TC-3242) |
| FR-277-AC-10 | Checking/lowering TC-3242's fixture of exactly 1,000 real enum type declarations, each with two variants, admits `model.declaration_records=1000`. All 1,000 types and their 2,000 variants are retained. At bound 999 it returns the model intake stop with setting `model.declaration_records`, bound 999 and needed count 1000, before S3. A separate `s3.nodes` stop uses the common stop record and does not use the model setting. | Test (TC-3242) |
| FR-277-AC-11 | Checking/lowering both TC-3242 link fixtures admits the 1,000-edge `extends` chain at `model.ancestor_steps=1000` and the 1,000-edge operation `redefines` chain across 1,001 types at `model.derivation_facts=1504502`; one below each bound returns the common stop naming its setting, bound and needed count. A separate S3 node stop returns the same common record with setting `s3.nodes` (FR-083-AC-5). These check/lower outcomes are independent of FR-869-AC-8's compile-only `emit.output_bytes` refusal for the redefinition package. | Test (TC-3242) |
| FR-277-AC-12 | For TC-3242's `Sequence<Integer>[0, 100000]` collection, default `model.sequence_maximum=10000` refuses model intake before S3 with the common stop cause `search-limit`, bound 10000, needed maximum 100000 and setting `model.sequence_maximum` (FR-506-AC-2/7; FR-255 Behavior 1). With that setting raised to 100000, `check`/lower succeeds at its counted `s3.nodes`; one below returns the common stop with cause `search-limit`, configured bound, needed count and setting. | Test (TC-3242) |
| FR-277-AC-13 | Reference-aware task-product and zone-certificate wire construction and restoration, including a zone with no edges and a task product with no subtractions, use one original caller work/storage budget and Cancel for scalar operations and nested members. Fresh exact measured work/storage budgets succeed; work one short or storage one short denies before the next operation and returns no partial carrier. Two nested scalar groups that fit separately still deny when their combined spend exceeds the shared budget. Pre-cancellation and cancellation triggered by a later work/storage callback preserve the original cause and full member pointer. Checked dimension/size overflow and a denied scalar reservation cannot allocate or return partial success. Sufficient resources retain canonical bytes, native round trips and existing malformed-member pointers/order. | Test |
| FR-277-AC-14 | For each standalone reference-aware transition, task template, task-product certificate and zone certificate writer, let N be the canonical UTF-8 byte length of its complete expected carrier. At the caller scope byte bound N the writer returns that carrier; at N−1 it returns the existing typed `identity.input_bytes` refusal carrying the configured bound and attempted count, with no carrier. Controls include scalar-only certificates, escaped/non-ASCII metadata, supplied identity and nested task-product/template/transition members whose individual encodings fit but whose complete carrier exceeds the bound. Nested builders share one outer-root byte check without resetting its allowance or separately charging nested roots; reusing the scope for another top-level carrier reapplies the same byte ceiling and preserves cumulative actual work/storage. | Test |
| FR-277-AC-15 | With the nominated Exact cohort, reference-aware restoration of canonical `1/2` and a canonical non-integer rational with a multi-limb part returns the distinct rational-construction helper-unavailable cause citing QSL-3916 at the full scalar member pointer. Canonical `3/1` and a multi-limb integer over denominator `1` restore successfully. A missing/wrong-kind member, zero or negative denominator, and `2/4` preserve the existing malformed/noncanonical scalar refusal instead. A work/storage denial or original cancellation before the next reserved parse/canonicality operation retains that cause. Scalar integer and integer-rational certificate routes, unrelated members and rational encoding remain supported; no unreserved Rational construction, copied arithmetic or replacement numeric cap is used. | Test, Inspection |
| FR-277-AC-16 | A genuine checked unit with a missing temporal clock selection reaches graph-only emission and builds its declaration/occurrence identity indexes on the same original emission metadata ledger. Observed work and storage increase during the index phase after producer work has already been charged. Fresh exact total work/storage ceilings retain the complete original canonical graph and the same available/unavailable identities; work one short, storage one short and zero deny before the next operation with the original typed setting, bound, attempted count and first unpaid locus, and publish no partial graph. The earlier missing-clock cause cannot replace this resource denial. Cancellation retains its original cause; adding further graph declarations increases accounted index work/storage rather than bypassing the original allowance. | Test |
| FR-277-AC-17 | When provided on a single-threaded route or where dispatch order is deterministic by construction, `--stop-at-step N` injects before dispatch N's effects; repeating N under the same build, input, effective bounds and route reproduces the same stopped prefix. A stop inside a kernel operation replays from that operation's entry. Parallel routes make no stable task-number or stop-at-N reproducibility assertion. Changing the build may change the task number or prefix. `steps` and stop-at-N evidence are excluded from portable comparisons, certificates, identity, parity and cross-build assertions. CI does not assert N or stop-at-N prefixes; it uses named bounds, fake clocks or injected cancellation for stable stops (QSL-4936 §7 R6; QSL-4937 design ruling). | Inspection |

## Dependencies

- [IR-718 SPEC](https://linear.app/agent-ix/issue/IR-718/spec-filament-exact-bounded-fallible-decimal-membership-for-supplied)
  and [IR-719 implementation](https://linear.app/agent-ix/issue/IR-719/quire-exactfsv-implement-bounded-decimal-membership-and-supplied):
  reviewed and implemented bounded Decimal membership plus actual typed
  FSV/FSL integration; missing qualification is a blocker, not a new outcome.
- [FR-255](FR-255-name-the-setting-that-raises-a-reached-limit.md): the
  the setting registry and cross-entry-point mapping; the supplied-value
  ceilings are not registry rows, and its Behavior 1 carrying-type table
  classifies their limits type.
- [ADR-014](../decisions/ADR-014-temporal-trace-and-boundedness-architecture.md):
  B-2 carrying-type classification of the supplied-value limits type.
- [NFR-009](../non-functional/NFR-009-bound-composed-evaluation.md): its
  value and storage limits remain binding.
- [FR-090](FR-090-return-a-family-outcome-or-a-typed-family-refusal.md) and
  [FR-096](FR-096-stage-limits-refusal-records-and-readers-carry-a-locus.md):
  the carrier and context mapping the supplied-phase failure arm extends.
- [FSpec FR-323](ix://agent-ix/filament-specification/FR-323): the shared
  envelope authority for the replay request's `limits.supplied` member and
  the phase-aware limit projection.
- ADR-029 LC-4: caller limits.
- ADR-030 D-1: depth is not a limit.
- ADR-013 T-4: `LimitExceeded`.
- [FR-096](FR-096-stage-limits-refusal-records-and-readers-carry-a-locus.md): the locus a limit carries.
- [FR-003](FR-003-format-native-source.md): the format operation and its
  output-byte refusal.
- [FR-275](FR-275-take-a-typed-request-limits-and-cancel-on-every-lifecycle-operation.md): the operations.
- FSpec FR-300: explicit limits on every request.

## References

- QSL-390 (ARCH-50), QSL-393 (V1-A06).
- QSL-381: the depth ruling ADR-030 records.
- FSpec FR-300, FR-460, FR-461 (STD-141, STD-143): the FSpec half.
