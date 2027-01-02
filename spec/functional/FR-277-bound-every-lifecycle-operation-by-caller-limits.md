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

An evaluator context may keep a build-specific local u64 count of selected
evaluation events. A route may use periodic checkpoints to observe deadline or
cancellation, but the count itself is not a limit, stop condition or verdict
input.

## Supplied-value phase contract

### Supplied-value phases

Checked-call admission and replay argument conversion SHALL preserve the
original membership rules and parameter identities. Invalid kinds retain
`WrongValueKind`. Already admitted nested values retain the FSV FR-109
trusted membership boundary. Union payload validation follows FR-321.
Conversion counts semantic nodes according to FR-098's result structure.

`supplied.numeric_magnitude_bits` limits the size of each supplied Integer
and Rational, including the operands the admitting helper inspects. Its
published default is 4096 bits. An oversized value stops with the configured
bound and exact needed bit length; zero has bit length one. A malformed bound
is refused before admission. The caller's original cancellation reaches both
phases and their helpers. Failure before evaluation retains the parameter
position when known and returns no value. Allocation failure and checked
size overflow preserve their original typed causes.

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

### Selected independently bounded helper-input contract

Released kernel Boolean
numeric membership and FSV declaration-map/ancestor search expose no
original-Cancel hooks. The helper-input contract establishes finite operand
sizes and the owning operation checks cancellation before and after invocation. FSL SHALL NOT copy their algorithms or extend private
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

## Reference carrier resource scope

Package-bound transition, task-product and zone certificate carriers SHALL
preserve the caller's cancellation through scalar processing and nested
members. Each owner SHALL check representation size arithmetic before
allocation and preserve the original typed failure and nested member pointer.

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
root. Each independent outer carrier receives the same configured input size check.

A complete-root size refusal retains the configured bound, needed canonical
byte count and `identity.input_bytes` setting. Failure returns no partial
carrier or restored certificate. Valid canonical rationals restore including
denominator one and multi-limb parts. Malformed members, a nonpositive
denominator and an unreduced rational retain their original typed refusals.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-277-AC-1 | For each field of the limits types of all twelve operations (`parse`, `format`, `select`, `check`, `check_fences`, `package`, `execute`, `analyze`, `monitor`, `replay`, `inspect` and `render`), running the operation over its TC-755 step 6 input with that field one below the needed size/count returns FR-286's common stop record naming cause, setting, bound and needed amount; `intake.input_bytes` uses `input-limit`. The formatter retains FR-003's typed size diagnostic for `format.output_bytes`. `execute` returns `Incomplete` with the record; `analyze` settles each open item `incomplete` with that stop as its cause. At the exact needed bound, the operation succeeds. The supplied-value limits type is covered by AC-4 and AC-5. | Test (TC-758, TC-931) |
| FR-277-AC-2 | On a thread with the platform's default stack, a source whose body is a 100,000-term sum checks successfully when the caller raises `s3.nodes` to fit it, and with `s3.nodes` one below its node count refuses with `LimitExceeded` naming `s3.nodes`; no outcome names a depth. | Test (TC-758) |
| FR-277-AC-3 | `execute` stops at its configured value, storage, live-frame or search bound with the shared stop record carrying cause, setting, bound, needed size or count, location, call stack and route position. The result carries no evaluator usage total. | Test (TC-758) |
| FR-277-AC-4 | Checked-call admission and replay conversion distinguish an invalid input, a reached value-size bound, original cancellation and allocation failure. A pre-call stop gives no evaluated result. | Test |
| FR-277-AC-5 | Cancellation during a later supplied argument preserves its original cause. Allocation failure returns no partially admitted value. | Test |
| FR-277-AC-6 | For each claimed supported supplied-family path, qualification identifies every required indivisible helper and its authoritative operation, actual finite bounds for all operands/inputs, finite work and peak temporary-storage proof, original-Cancel response boundary, actual fallible failure route where storage is required and reviewed typed consumer mapping. Omitting any premise blocks implementation qualification, not a fabricated runtime result. Decimal's tiny [0,100], 1@0, scale-2 allocation falsifier remains blocked until reviewed IR-718/implemented IR-719 capability and typed integration satisfy these premises; once enabled, FR-098 AC-10's positive Decimal replay remains mandatory. TC-906 steps 8-9 inspect this prerequisite and its missing-premise negative control. | Analysis (TC-906) |
| FR-277-AC-7 | `supplied.numeric_magnitude_bits` admits a fitting value and stops on a larger value, reporting its exact needed bit length and operand location. | Test |
| FR-277-AC-8 | On the 1,000-nested-`not` TC-3242 source, `check`/lower succeeds with `s3.nodes` at the entered node count; one below returns `LimitExceeded` with kind node count, bound one below the count, that count as the refused count, and setting `s3.nodes`. No outcome names a depth (FR-277-AC-1/2). | Test (TC-3242) |
| FR-277-AC-9 | On TC-3242's left-associated sum of exactly 10,000 integer terms, `check`/lower succeeds when the caller raises `s3.nodes` to the entered-node count; one below returns `LimitExceeded` naming `s3.nodes`, with the configured bound and refused count. | Test (TC-3242) |
| FR-277-AC-10 | Checking/lowering TC-3242's fixture of exactly 1,000 real enum type declarations, each with two variants, admits `model.declaration_records=1000`. All 1,000 types and their 2,000 variants are retained. At bound 999 it returns the model intake stop with setting `model.declaration_records`, bound 999 and needed count 1000, before S3. A separate `s3.nodes` stop uses the common stop record and does not use the model setting. | Test (TC-3242) |
| FR-277-AC-11 | Checking/lowering both TC-3242 link fixtures admits the 1,000-edge `extends` chain at `model.ancestor_steps=1000` and the 1,000-edge operation `redefines` chain across 1,001 types at `model.derivation_facts=1504502`; one below each bound returns the common stop naming its setting, bound and needed count. A separate S3 node stop returns the same common record with setting `s3.nodes` (FR-083-AC-5). These check/lower outcomes are independent of FR-869-AC-8's compile-only `emit.output_bytes` refusal for the redefinition package. | Test (TC-3242) |
| FR-277-AC-12 | For TC-3242's `Sequence<Integer>[0, 100000]` collection, default `model.sequence_maximum=10000` refuses model intake before S3 with the common stop cause `search-limit`, bound 10000, needed maximum 100000 and setting `model.sequence_maximum` (FR-506-AC-2/7; FR-255 Behavior 1). With that setting raised to 100000, `check`/lower succeeds at its counted `s3.nodes`; one below returns the common stop with cause `search-limit`, configured bound, needed count and setting. | Test (TC-3242) |
| FR-277-AC-13 | Task-product and zone-certificate construction and restoration preserve caller cancellation and typed allocation or size failures at the original member. | Test |
| FR-277-AC-14 | For each standalone reference-aware transition, task template, task-product certificate and zone certificate writer, let N be the canonical UTF-8 byte length of its complete expected carrier. At the caller scope byte bound N the writer returns that carrier; at N−1 it returns the existing typed `identity.input_bytes` refusal carrying the configured bound and attempted count, with no carrier. Controls include scalar-only certificates, escaped/non-ASCII metadata, supplied identity and nested task-product/template/transition members whose individual encodings fit but whose complete carrier exceeds the bound. Nested builders share one outer-root byte check without resetting its allowance or separately charging nested roots; reusing the scope for another top-level carrier reapplies the same byte ceiling and preserves cumulative actual work/storage. | Test |
| FR-277-AC-15 | Reference-aware restoration of canonical `1/2` and a canonical non-integer rational with a multi-limb part succeeds at the task-product and zone-certificate carriers and writes the same bytes back, as do canonical `3/1` and a multi-limb integer over denominator `1`. A missing/wrong-kind member, zero or negative denominator, and `2/4` preserve the existing malformed/noncanonical scalar refusal. A work/storage denial or original cancellation during parsing or construction retains that cause. No unreserved Rational construction, copied arithmetic or replacement numeric cap is used. | Test, Inspection |
| FR-277-AC-16 | Graph-only emission for a checked unit with a missing temporal clock preserves its declaration and occurrence indexes under the canonical output size bound. A cancelled emission produces no artifact. | Test |
| FR-277-AC-17 | Candidate exploration remains bounded by the caller's candidate limit. The evaluator step count is diagnostic-only and is excluded from portable result comparisons, certificates, identity and parity assertions. | Inspection |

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
